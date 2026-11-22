"""ADR 0026 S4: the constant entries' producer and corpus runner.

The producer is untrusted; the Lean run (`Risch.Const.integrateC`) decides every answer.

Modes:
  ~/venvs/risch/bin/python -I scripts/const_frontend.py produce RUBI_DIR
      For each entry of IDS: `e` is the corpus's own JSON tree (`corpus/explog_excluded.json`,
      field `expr`); `G` is Rubi's antiderivative (RUBI_DIR holds the two files of Rubi's test suite
      that `scripts/make_expcorpus.py` reads), put through `make_expcorpus.py`'s `sugar_tree`; `x0`
      is the sample point, the first of CANDIDATES where both trees read finitely as floats (a
      search heuristic only: the run certifies every condition near it, KC8). Writes the witnesses
      to `corpus/const_entries.json`.
  python3 scripts/const_frontend.py run --no-lock [--jobs N] [--timeout SECS] [ID ...]
      Each entry of `corpus/const_entries.json` through `integrateC e G x0` (interpreted
      `#eval`, `lake env lean`), in a fresh ~/scratch/const_frontend-XXXXXXXX/ directory; writes
      `corpus/CONST_RESULTS.md`. Correctness mode only (CLAUDE.md rule 12): no gate lock is
      taken, the run is `nice 19`, and the times printed are not measurements. `--no-lock` is
      required, so no run is mistaken for a timing measurement. The compiled runs recorded in
      `corpus/const_compiled.json` are merged in (see `render`), so a regeneration keeps them.
  python3 scripts/const_frontend.py render
      Rewrites `corpus/CONST_RESULTS.md` from its own interpreted table and
      `corpus/const_compiled.json`, without running Lean (after adding a compiled run).
  python3 scripts/const_frontend.py control
      The fail-closed negative control (rule 9; re-review N-1): an entry whose `e` uses an unknown
      function must stop with `parse error: unsupported function nosuchfn` and a nonzero exit, and
      an honest entry (`∫ 1/x = log x` at `x0 = 2`) must answer `integral`. Exit 0 iff both hold.

Every `integral` line states the answer as signed off (ADR 0026 decision 10, re-review N-1):
"e = G′ wherever G's conditions hold, including the certified interval around x₀ = … (radius
2^-p, prec p)".
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = Path(os.path.expanduser("~/scratch"))
ENTRIES = ROOT / "corpus" / "const_entries.json"
RESULTS = ROOT / "corpus" / "CONST_RESULTS.md"
# Compiled runs (`lake exe construn ID`, Scripts/ConstRun.lean) of entries the interpreted run does not
# finish; added by hand, merged into every regeneration of RESULTS (ADR 0026, "Compiled runs").
COMPILED = ROOT / "corpus" / "const_compiled.json"

# The entries measured in ADR 0026's "Corpus reach" (the Rubi exp/log entries with constants).
IDS = ["R-exp-1233", "R-exp-1235", "R-exp-1236", "R-exp-843", "R-exp-1214", "R-exp-1215",
       "R-log-475", "R-log-485", "R-exp-1234", "R-exp-1063", "R-exp-1239"]

CANDIDATES = ["2", "3", "5/2", "1/2", "7", "-2", "-1/2"]

PRELUDE = r'''import Risch

namespace ConstCorpus
open Risch Risch.Build Risch.Const Risch.Interval

/-- The answer as signed off (ADR 0026 decision 10, re-review N-1), with the witness's interval. -/
def kindC {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → String
  | .integral _ _ _ _ _ p _ =>
    s!"integral: e = G′ wherever G's conditions hold, including the certified interval around x₀ = {x₀} (radius 2^-{p}, prec {p})"
  | .refused w => "refused: " ++ w

/-- Fails closed (re-review N-1): a parse error stops the run instead of reading `0`. -/
def P (s : Sugar) : Except String Expr := match desugar s with
  | .ok p => .ok p.expr
  | .error m => .error s!"parse error: {m}"

def scs (e G : Expr) : String :=
  s!"realOnly={(sideConds e G .realOnly).length} structural={(sideConds e G .structural).length} openC={(sideConds e G .openC).length} fromE={(sideConds e G .fromE).length}"

def runOne (name : String) (e? G? : Except String Expr) (x₀ : ℚ) : IO Unit := do
  match e?, G? with
  | .ok e, .ok G =>
    IO.println s!"RESULT {name}: {kindC (integrateC e G x₀)} [{scs e G}]"
  | .error m, _ | _, .error m => throw (IO.userError s!"{name}: {m}")

end ConstCorpus
'''


def lean_q(s):
    if "/" in s:
        p, q = s.split("/")
        return f"(({p} : ℚ) / {q})"
    return f"(({s} : ℚ))"


def sugar(j):
    """JSON tree -> Lean `Sugar` text (the rules of `Scripts/ExpCorpus.lean`'s `parseSugar`)."""
    if isinstance(j, str):
        return ".x" if j == "x" else f'(.num "{j}")'
    if isinstance(j, (int, float)):
        return f'(.num "{j}")'
    op, args = j[0], j[1:]
    if op in ("+", "*"):
        c = ".add" if op == "+" else ".mul"
        acc = sugar(args[0])
        for a in args[1:]:
            acc = f"({c} {acc} {sugar(a)})"
        return acc
    if op == "-":
        return f"(.sub {sugar(args[0])} {sugar(args[1])})"
    if op == "/":
        return f"(.div {sugar(args[0])} {sugar(args[1])})"
    if op in ("neg", "inv", "sqrt", "exp", "log"):
        return f"(.{op} {sugar(args[0])})"
    if op == "^":
        base, c = args
        if isinstance(c, str) and c != "x":
            try:
                Fraction(c)
                return f"(.pow {sugar(base)} {lean_q(c)})"
            except ValueError:
                pass
        return f"(.powE {sugar(base)} {sugar(c)})"
    return f'(.fn "{op}" {sugar(args[0])})'


def num(j, x0):
    """Untrusted float reading of a JSON tree at x = x0, or None where a condition looks violated.
    Only a search heuristic for the sample point."""
    import math

    def go(j):
        if isinstance(j, str):
            return x0 if j == "x" else float(Fraction(j))
        if isinstance(j, (int, float)):
            return float(j)
        op, args = j[0], [go(a) for a in j[1:]]
        if any(a is None for a in args):
            return None
        if op == "+":
            return sum(args)
        if op == "*":
            return math.prod(args)
        if op == "-":
            return args[0] - args[1]
        if op == "neg":
            return -args[0]
        if op in ("/", "inv"):
            d = args[-1]
            return None if abs(d) < 1e-3 else (args[0] / d if op == "/" else 1 / d)
        if op in ("log", "sqrt"):
            if args[0] < 1e-3:
                return None
            return math.log(args[0]) if op == "log" else math.sqrt(args[0])
        if op == "exp":
            return math.exp(args[0]) if args[0] < 700 else None
        if op == "^":
            b_, c = args
            if c == int(c) and isinstance(j[2], str) and j[2] != "x":
                if c < 0 and abs(b_) < 1e-3:
                    return None
                return b_ ** int(c)
            return None if b_ < 1e-3 else b_ ** c
        return None
    try:
        return go(j)
    except (OverflowError, ValueError, ZeroDivisionError):
        return None


def sample_point(etree, Gtree):
    for c in CANDIDATES:
        x = float(Fraction(c))
        if num(etree, x) is not None and num(Gtree, x) is not None:
            return c
    return CANDIDATES[0]


def produce(rubi_dir):
    sys.path.insert(0, str(ROOT / "scripts"))
    import make_expcorpus as M
    from sympy import sympify
    from sympy.parsing.mathematica import parse_mathematica
    ex = {e["id"]: e for e in json.load(open(ROOT / "corpus" / "explog_excluded.json"))}
    out = []
    for i in IDS:
        ent = ex[i]
        fname = ent["source"].split(", ")[1]
        lineno = int(ent["source"].rsplit("line ", 1)[1])
        line = (Path(rubi_dir) / fname).read_text(encoding="utf-8").splitlines()[lineno - 1].strip()
        p = M.split_top(line)
        F = parse_mathematica(p[3])
        Gtree = M.sugar_tree(sympify(str(F), locals={"x": M.x}, evaluate=False))
        out.append({"id": i, "f": ent["f_sympy"], "e": ent["expr"], "G": Gtree,
                    "rubi_antiderivative": p[3], "x0": sample_point(ent["expr"], Gtree)})
    ENTRIES.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"wrote {ENTRIES.relative_to(ROOT)} ({len(out)} entries)")


def lean_file(name, etree_sugar, Gtree_sugar, x0):
    return (PRELUDE + "\nopen ConstCorpus in\n"
            + f'#eval runOne "{name}" (P {etree_sugar})\n  (P {Gtree_sugar}) {lean_q(x0)}\n')


def run_lean(work, name, text, timeout):
    f = work / f"{name}.lean"
    f.write_text(text, encoding="utf-8")
    t0 = time.monotonic()
    try:
        r = proclimit.run_lean(["nice", "-n", "19", "lake", "env", "lean", str(f)], cwd=ROOT,
                               timeout=timeout)
        out, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired:
        out, rc = "", None
    return rc, out, time.monotonic() - t0


def parse_result(name, rc, out):
    if rc is None:
        return "timeout", None
    m = re.search(r"^RESULT " + re.escape(name) + r": (.*)$", out, re.M)
    if rc == 0 and m:
        line = m.group(1)
        return ("integral" if line.startswith("integral") else "refused"), line
    return "error", (out.strip().splitlines() or ["(no output)"])[-1]


KINDS = ("integral", "refused", "timeout", "error")


def answer_kind(answer):
    """The kind of a `RESULT` answer, or of an `undetermined: over N s` / `error: …` line."""
    for k, pre in (("integral", "integral: "), ("refused", "refused: "),
                   ("timeout", "undetermined: over "), ("error", "error: ")):
        if answer.startswith(pre):
            return k
    raise ValueError(f"unrecognized answer: {answer!r}")


def load_compiled(path, entries):
    """`corpus/const_compiled.json`, checked: fails closed on a missing field, an unknown or repeated
    id, or an answer that is not a `RESULT` line (`integral: …`, `refused: …`) or a timeout."""
    if not path.exists():
        return []
    known = {e["id"] for e in entries}
    rows, seen = json.load(open(path, encoding="utf-8")), set()
    if not isinstance(rows, list):
        raise ValueError(f"{path.name}: not a list")
    for r in rows:
        for f in ("id", "answer", "time_s"):
            if f not in r:
                raise ValueError(f"{path.name}: an entry has no {f}: {r}")
        if r["id"] not in known:
            raise ValueError(f"{path.name}: unknown entry {r['id']}")
        if r["id"] in seen:
            raise ValueError(f"{path.name}: {r['id']} twice")
        seen.add(r["id"])
        if answer_kind(r["answer"]) == "error":
            raise ValueError(f"{path.name}: {r['id']}: an error is not a compiled result")
    return rows


def render(res, jobs, timeout, compiled):
    """CONST_RESULTS.md's text: the interpreted rows `res` (entry, kind, line, seconds) and the
    compiled rows. The combined total takes an entry's compiled answer only where the interpreted
    run timed out; a compiled answer that contradicts a definite interpreted one is an error."""
    counts = {k: sum(1 for r in res if r[1] == k) for k in KINDS}
    rows = []
    for e, kind, line, dt in res:
        ans = {"integral": "**integral**" + (line or "")[len("integral"):], "refused": line or "",
               "timeout": f"undetermined: over {timeout} s", "error": f"error: {line}"}[kind]
        rows.append(f"| {e['id']} | `{e['f']}` | `{e['rubi_antiderivative']}` | {e['x0']} | {ans} | "
                    f"{dt:.0f} s |")
    total = f"**{counts['integral']} integral, {counts['refused']} refused, {counts['timeout']} undetermined (over {timeout} s), {counts['error']} errors, of {len(res)}."
    section = ""
    if compiled:
        interp = {e["id"]: kind for e, kind, _, _ in res}
        comb = dict(interp)
        for c in compiled:
            ck, ik = answer_kind(c["answer"]), interp.get(c["id"])
            if ik in ("integral", "refused") and ck in ("integral", "refused") and ck != ik:
                raise ValueError(f"{c['id']}: compiled {ck} contradicts interpreted {ik}")
            if ik is None:
                raise ValueError(f"{c['id']}: a compiled row without an interpreted row")
            if ik == "timeout":
                comb[c["id"]] = ck
        cc = {k: sum(1 for v in comb.values() if v == k) for k in KINDS}
        dates = sorted({c.get("date", "") for c in compiled} - {""})
        total += (f" With the compiled runs below ({', '.join(dates)}): {cc['integral']} integral, "
                  f"{cc['refused']} refused, {cc['timeout']} undetermined, {cc['error']} errors, "
                  f"of {len(comb)}.")
        crow = []
        for c in compiled:
            a = c["answer"]
            if answer_kind(a) == "integral":
                a = "**integral**" + a[len("integral"):]
            crow.append(f"| {c['id']} | {a} | {c['time_s']} s |")
        section = """
## Compiled runs (merged from `corpus/const_compiled.json`)

Entries the interpreted run did not finish, run with `lake exe construn ID`
(`Scripts/ConstRun.lean`, which prints the same `RESULT` line). Correctness runs: no gate lock,
`nice -n 19`, a memory cap and a `timeout`; the times are not measurements. Each regeneration of
this file merges `corpus/const_compiled.json` (each entry's command and date are there); the
provenance, parse-equivalence check and controls are in ADR 0026's build log, "Compiled runs".

| entry | answer (compiled) | time |
|---|---|---|
""" + "\n".join(crow) + "\n"
    total += "**"
    return f"""# ADR 0026: constants as indeterminates, corpus record

Generated by `python3 scripts/const_frontend.py run --no-lock --jobs {jobs} --timeout {timeout}`
from `corpus/const_entries.json` (the untrusted witnesses: `G` is Rubi's antiderivative, `x₀` the
producer's sample point; `const_frontend.py produce`). Each answer is `Risch.Const.integrateC e G x₀`,
run interpreted in Lean. An `integral` answer means (ADR 0026, KC3 and KC8, proved):
**`e = G′` wherever `G`'s conditions hold, including the certified interval around `x₀`**. The
sample point `x₀`, the radius `2^-p` and the precision `p` are printed on each line. The witness
chooses the interval and the branch (decision 10). Correctness runs (CLAUDE.md rule 12): no gate
lock, `nice 19`; the times are not measurements.

{total}

| entry | integrand | `G` (Rubi) | `x₀` | answer | time |
|---|---|---|---|---|---|
""" + "\n".join(rows) + "\n" + section


def parse_results(text, entries):
    """The interpreted rows, `--jobs` and `--timeout` of a CONST_RESULTS.md text (for `render`)."""
    m = re.search(r"--jobs (\d+) --timeout (\d+)`", text)
    if not m:
        raise ValueError("no `--jobs N --timeout T` in the header")
    jobs, timeout = int(m.group(1)), int(m.group(2))
    by_id = {e["id"]: e for e in entries}
    head = text.split("\n## ", 1)[0]
    res = []
    for ln in head.splitlines():
        cells = [c.strip() for c in ln.strip().strip("|").split(" | ")]
        if len(cells) != 6 or cells[0] not in by_id:
            continue
        ans, dt = cells[4], float(cells[5].removesuffix(" s"))
        if ans.startswith("**integral**"):
            ans = "integral" + ans[len("**integral**"):]
        kind = answer_kind(ans)
        line = {"integral": ans, "refused": ans, "timeout": None, "error": ans[len("error: "):]}[kind]
        res.append((by_id[cells[0]], kind, line, dt))
    if not res:
        raise ValueError("no interpreted rows")
    return res, jobs, timeout


def render_mode(args):
    entries = json.load(open(ENTRIES))
    res, jobs, timeout = parse_results(RESULTS.read_text(encoding="utf-8"), entries)
    RESULTS.write_text(render(res, jobs, timeout, load_compiled(COMPILED, entries)), encoding="utf-8")
    print(f"wrote {RESULTS} ({len(res)} interpreted rows, compiled rows merged)")
    return 0


def run(args):
    if not args.no_lock:
        sys.exit("run: --no-lock is required (correctness mode, rule 12; times are not measurements)")
    entries = json.load(open(ENTRIES))
    if args.ids:
        entries = [e for e in entries if e["id"] in args.ids]
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="const_frontend-", dir=SCRATCH))

    def one(e):
        rc, out, dt = run_lean(work, e["id"], lean_file(e["id"], sugar(e["e"]), sugar(e["G"]), e["x0"]),
                               args.timeout)
        (work / f"{e['id']}.out").write_text(out, encoding="utf-8")
        kind, line = parse_result(e["id"], rc, out)
        print(f"{e['id']}: {line if kind in ('integral', 'refused') else kind + ': ' + str(line)} "
              f"({dt:.1f} s)", flush=True)
        return e, kind, line, dt

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        res = list(ex.map(one, entries))
    ran = {e["id"] for e in entries}
    compiled = [c for c in load_compiled(COMPILED, json.load(open(ENTRIES))) if c["id"] in ran]
    text = render(res, args.jobs, args.timeout, compiled)
    counts = {k: sum(1 for r in res if r[1] == k) for k in ("integral", "refused", "timeout", "error")}
    if args.ids:
        print(text)
    else:
        RESULTS.write_text(text, encoding="utf-8")
        print(f"wrote {RESULTS}")
    shutil.rmtree(work, ignore_errors=True) if counts["error"] == 0 else print(f"kept {work}")
    return 0 if counts["error"] == 0 else 1


def control(args):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="const_frontend-control-", dir=SCRATCH))
    fails = []
    rc, out, _ = run_lean(work, "N1control", lean_file("N1control", '(.fn "nosuchfn" .x)', ".x", "2"),
                          900)
    if rc == 0 or "parse error: unsupported function nosuchfn" not in out:
        fails.append(f"unknown function: expected a parse error and a nonzero exit, got rc={rc}")
    rc, out, _ = run_lean(work, "honest", lean_file("honest", '(.inv .x)', '(.log .x)', "2"), 900)
    kind, line = parse_result("honest", rc, out)
    if kind != "integral":
        fails.append(f"honest ∫ 1/x = log x: expected integral, got {kind}: {line}")
    if fails:
        print("const_frontend control FAILED:\n" + "\n".join("  " + f for f in fails) + f"\nkept {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print("const_frontend control passed (the unknown function fails closed; ∫ 1/x answers integral)")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="mode", required=True)
    p = sub.add_parser("produce")
    p.add_argument("rubi_dir")
    r = sub.add_parser("run")
    r.add_argument("--no-lock", action="store_true")
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("--timeout", type=int, default=900)
    r.add_argument("ids", nargs="*")
    sub.add_parser("control")
    sub.add_parser("render")
    args = ap.parse_args()
    if args.mode == "produce":
        produce(args.rubi_dir)
        return 0
    if args.mode == "run":
        return run(args)
    if args.mode == "render":
        return render_mode(args)
    return control(args)


if __name__ == "__main__":
    sys.exit(main())
