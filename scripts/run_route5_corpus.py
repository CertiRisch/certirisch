"""ADR 0031 amendment R, stage RF-2: `routeExpr5` on the 71 genus-0 entries, through the compiled
routed check `routecheck` (the R5 family).

Usage:
    nice -n 19 ~/venvs/risch/bin/python -I scripts/run_route5_corpus.py [--secs S] [--jobs J]
        [--only LINE,...]
    python3 -I scripts/run_route5_corpus.py --selftest

1. The entries: corpus/g0f_entries.json (71), each through ADR 0008's sugar from its sympy text in
   corpus/hyp_results.json: the router's own `e`, with empty `pr`, `pr2` (the spike's routed run
   with every producer gave no verdict on the 71).
2. `toG0F e`, printed by Lean (`Risch.G0F.Route.toG0F`; no integration), one Lean file under
   proclimit (1800 s, 6 GB).
3. G0-F's certificate for exactly that input: scripts/g0f_produce_one.py --input, one child process
   per entry under proclimit (600 s, 6 GB; ADR 0031 T7). An entry without one runs with the empty
   certificate (G0-F refuses; `routeExpr4`'s answer).
4. The R5 family (`r5s s c`: `routeExpr5`'s verdict and route) written with unknown expectations,
   `routecheck` built, and **each entry run alone** (`routecheck --only R5:<id>`) under proclimit
   with the per-entry limit `--secs` (default 2400 s, 40 minutes: lead, 2026-11-20, about 2x the
   slowest solo time. Five entries, G0F-1376, 1377, 1388, 1389 and 1392, take 1,059-1,199 s solo on
   main and dropped out under load twice on 2026-11-20 at the earlier 1200 s, which left no
   margin; 1200 s was set on 2026-11-16, when the slowest entry that finished took 1,114 s).
5. **The comparison stops the run (exit 1, nothing written)** on: a `g0f refused` answer (RF9 rules
   it out); a `g0f` answer on an entry without a certificate; a parse error; an entry missing;
   routed reach below 44 (stop trigger T5). A `g0f` answer replaced a `rootOverLog` report by RF9;
   stop triggers T4 and T6 are that lemma's checks, and every `base` answer's report kind is recorded.
6. The answers are recorded as the family's expectations (corpus/route5_results.json); the entries
   that finish within ROUTECHECK_MAX_MS are marked for `routecheck` (CI runs it with a 30 min step
   limit), the family regenerated, `routecheck` rebuilt, and `routecheck --prefix R5:` must pass
   every marked check and `--wrong --prefix R5:` must fail every one (rule 9); when no entry is
   marked (all over the threshold) this check is a no-op, with a message (lead, 2026-11-20). Results:
   corpus/route5_results.json and corpus/ROUTE5_RESULTS.md.

A correctness run: it asks what the code answers and whether it finishes, so it never takes the
gate lock (CLAUDE.md rule 12; the lead, 2026-11-16); run it at `nice -n 19`. Untrusted: the
translation's printout, the producer and this script. Trusted: the Lean run's answer.

**Before every merge that touches `Risch/Route/` or `Risch/G0F/`** (the lead, 2026-11-16), run this
script in full (no gate lock, `nice -n 19`, the default 2400 s per entry) on the branch, and record
its result line (`route5: N g0f integral of 71; {...}`) in that merge's message. Why: CI's
`routecheck` re-checks only the entries that finish within ROUTECHECK_MAX_MS; the slower `g0f`
answers (929-1,199 s on 2026-11-16) are checked by this run alone.
"""
import argparse
import json
import re
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402

ENTRIES = ROOT / "corpus" / "g0f_entries.json"
HYP = ROOT / "corpus" / "hyp_results.json"
RESULTS_MD = ROOT / "corpus" / "ROUTE5_RESULTS.md"
BIN = ROOT / ".lake" / "build" / "bin" / "routecheck"
WORK = Path.home() / "scratch" / "route5-corpus"
MIN_REACH = 44                 # T5
ROUTECHECK_MAX_MS = 600_000    # entries slower than this stay out of CI's routecheck (the lead decides)
SECS_DEFAULT = 2400            # per-entry limit: about 2x the slowest solo time, 1,199 s (lead, 2026-11-20)
SLOWEST_SOLO_SECS = 1199       # G0F-1376/1377/1388/1389/1392: 1,059-1,199 s solo on main, 2026-11-20
ANS = re.compile(r"^(g0f integral|g0f refused|base report \w+|base (?:none|some true|some false))$")
LINE = re.compile(r"^(PASS|FAIL) (\S+): got (.*), expected (.*) \((\d+) ms\)$")


def compare(rows, got):
    """rows: the entries (with `cert`); got: id -> answer string. The problems that stop the run."""
    bad = []
    for r in rows:
        a = got.get(r["id"])
        if a is None:
            if r.get("over_limit"):
                continue
            bad.append(f"MISSING {r['id']}")
            continue
        if a.startswith("parse error"):
            bad.append(f"PARSE {r['id']}: {a}")
        elif not ANS.match(a):
            bad.append(f"UNREADABLE {r['id']}: {a}")
        elif a == "g0f refused":
            bad.append(f"G0F REFUSED {r['id']}: RF9 rules this out")
        elif a.startswith("g0f") and not r.get("cert"):
            bad.append(f"G0F WITHOUT CERTIFICATE {r['id']}")
    reach = sum(1 for a in got.values() if a == "g0f integral")
    if len(rows) >= 71 and reach < MIN_REACH:
        bad.append(f"T5: routed reach {reach} < {MIN_REACH}")
    return bad


def check_family(fam, jobs, run=subprocess.run):
    """The final check, (ok, message): `routecheck --prefix R5:` must pass every entry of `fam` (the
    entries marked for CI's routecheck) and `--wrong --prefix R5:` must fail every one (rule 9). An
    empty `fam` (every entry over ROUTECHECK_MAX_MS) is a no-op with a message, and routecheck is not
    run: with no R5 check it exits 1 (lead, 2026-11-20)."""
    if not fam:
        return True, (f"routecheck --prefix R5: no entry finishes within {ROUTECHECK_MAX_MS // 1000} s, "
                      f"so the family is empty: nothing to check (no-op)")
    for wrong, want in ((False, "PASS"), (True, "FAIL")):
        p = run([str(BIN)] + (["--wrong"] if wrong else []) + ["--prefix", "R5:", "--jobs", str(jobs)],
                cwd=ROOT, capture_output=True, text=True)
        out = [LINE.match(l) for l in p.stdout.splitlines() if LINE.match(l)]
        if p.returncode != 0 or len(out) != len(fam) or any(m.group(1) != want for m in out):
            return False, (f"routecheck --wrong --prefix R5: did not fail every check (exit {p.returncode})"
                           if wrong else
                           f"routecheck --prefix R5: did not pass every check (exit {p.returncode})")
    return True, f"routecheck --prefix R5: {len(fam)} passed; --wrong --prefix R5: {len(fam)} failed"


def selftest_family():
    """check_family with a fake routecheck: the empty family is a no-op (routecheck not run); a family
    is accepted only when every check passes and every --wrong check fails (negative controls)."""
    class P:
        def __init__(self, rc, lines):
            self.returncode, self.stdout = rc, "".join(l + "\n" for l in lines)

    def fake(plain, wrong):
        calls = []

        def run(cmd, **kw):
            calls.append(cmd)
            return wrong if "--wrong" in cmd else plain
        return run, calls

    line = lambda v, i: f"{v} R5:{i}: got g0f integral, expected g0f integral (5 ms)"
    fam = [{"id": "a"}, {"id": "b"}]
    run, calls = fake(P(1, []), P(1, []))  # what routecheck answers when no R5 check exists
    ok, msg = check_family([], 2, run)
    assert ok and "no-op" in msg and calls == [], ("empty family", ok, msg, calls)
    good = (P(0, [line("PASS", "a"), line("PASS", "b")]), P(0, [line("FAIL", "a"), line("FAIL", "b")]))
    run, calls = fake(*good)
    ok, msg = check_family(fam, 2, run)
    assert ok and len(calls) == 2, ("honest family", ok, msg)
    bad = {
        "a check failing": (P(0, [line("PASS", "a"), line("FAIL", "b")]), good[1]),
        "a --wrong check passing": (good[0], P(0, [line("FAIL", "a"), line("PASS", "b")])),
        "a check missing": (P(0, [line("PASS", "a")]), good[1]),
        "routecheck exit 1 with nothing run (a family of 2)": (P(1, []), good[1]),
        "routecheck exit 1 with every check passing": (P(1, good[0].stdout.splitlines()), good[1]),
    }
    for name, (plain, wrong) in bad.items():
        run, _ = fake(plain, wrong)
        assert not check_family(fam, 2, run)[0], f"selftest: {name} not rejected"
    return 1 + len(bad)


def selftest():
    # the per-entry limit keeps a real margin over the slowest solo time (lead, 2026-11-20)
    assert SECS_DEFAULT >= 2 * SLOWEST_SOLO_SECS - 1, \
        f"selftest: the default limit {SECS_DEFAULT} s is under 2x the slowest solo time {SLOWEST_SOLO_SECS} s"
    n_family = selftest_family()
    rows = [{"id": f"E{k}", "cert": "c"} for k in range(71)]
    honest = {f"E{k}": "g0f integral" for k in range(44)}
    honest.update({f"E{k}": "base report rootOverLog" for k in range(44, 46)})
    for k in range(46, 71):
        rows[k]["over_limit"] = True
    assert compare(rows, honest) == [], compare(rows, honest)
    cases = {
        "a g0f refusal": {**honest, "E0": "g0f refused"},
        "reach below 44": {**honest, "E0": "base report rootOverLog"},
        "a parse error": {**honest, "E44": "parse error: bad"},
        "an unreadable answer": {**honest, "E44": "base report"},
        "an entry missing": {k: v for k, v in honest.items() if k != "E45"},
    }
    for name, got in cases.items():
        assert compare(rows, got), f"selftest: {name} not rejected"
    nocert = [dict(r) for r in rows]
    nocert[0]["cert"] = None
    assert compare(nocert, honest), "selftest: a g0f answer without a certificate not rejected"
    print(f"selftest passed: honest rows pass, {len(cases) + 1} negative controls rejected; "
          f"check_family: the empty family a no-op, an honest family accepted, "
          f"{n_family - 1} negative controls rejected")


def entries(only):
    import make_expcorpus as mk
    import run_g0x_corpus as G
    from sympy import sympify
    hyp = {(r["file"], r["line"]): r for r in json.loads(HYP.read_text())}
    out = []
    for en in json.loads(ENTRIES.read_text()):
        if only and str(en["line"]) not in only:
            continue
        sy = hyp[(en["file"], en["line"])]["sympy"]
        tree = mk.sugar_tree(sympify(sy, locals={"x": mk.x}, evaluate=False))
        out.append({"id": f"G0F-{en['line']}", "file": en["file"], "line": en["line"],
                    "integrand": en["integrand"], "sympy": sy, "phis": en["phis"],
                    "sugar": G.sugar(tree), "cert": None, "want": None})
    return out


PRINT_HEADER = """import Risch

open Risch Risch.Build Risch.G0F Risch.G0F.Route

def rj : RExpr → String
  | .x => "[\\"x\\"]"
  | .rat q => s!"[\\"rat\\", \\"{q.num}/{q.den}\\"]"
  | .add a b => s!"[\\"add\\", {rj a}, {rj b}]"
  | .mul a b => s!"[\\"mul\\", {rj a}, {rj b}]"
  | .neg a => s!"[\\"neg\\", {rj a}]"
  | .inv a => s!"[\\"inv\\", {rj a}]"
  | .pow a k => s!"[\\"pow\\", {rj a}, {k}]"
  | .root i => s!"[\\"root\\", {i}]"

def inpJ (i : G0FInput) : String :=
  "{\\"nodes\\": [" ++ ", ".intercalate (i.nodes.map fun n => s!"[{rj n.base}, {n.q}]") ++
    "], \\"f\\": " ++ rj i.f ++ "}"

/-- As `routecheck`'s `mkPow` (the sugar's numeric exponent when `parseNum` reads one). -/
def mkPow (a : Sugar) (cs : String) (c : Sugar) : Sugar :=
  match parseNum cs with
  | some q => .pow a q
  | none => .powE a c

def tj (s : Sugar) : String :=
  match desugar s with
  | .ok p => (match toG0F p.expr with | some i => inpJ i | none => "none")
  | .error m => s!"parse error: {m}"
"""


def print_inputs(rows):
    WORK.mkdir(parents=True, exist_ok=True)
    f = WORK / "Inputs.lean"
    f.write_text(PRINT_HEADER + "\n".join(
        f'#eval IO.println ("IN {k} " ++ tj ({r["sugar"]}))' for k, r in enumerate(rows)) + "\n")
    st, secs, rss, rc, out, err = proclimit.run_limited(["lake", "env", "lean", str(f)], 1800, 6144, cwd=ROOT)
    if st != "ok" or rc != 0:
        raise SystemExit(f"printing toG0F failed ({st}, rc {rc}): {(out + err)[-1500:]}")
    got = {}
    for line in out.splitlines():
        if line.startswith("IN "):
            _, k, j = line.split(" ", 2)
            got[int(k)] = j
    return got


def certify(r, j, jobs_secs=600):
    st, secs, rss, rc, out, err = proclimit.run_limited(
        [sys.executable, "-I", str(ROOT / "scripts" / "g0f_produce_one.py"), "--input", "E", j,
         json.dumps(r["phis"])], jobs_secs, 6144, cwd=ROOT)
    r["producer"] = {"status": st, "secs": round(secs, 1), "peak_mb": round(rss)}
    if st == "ok" and rc == 0 and out.strip():
        o = json.loads(out.strip().splitlines()[-1])
        r["producer"]["result"] = o["status"]
        if o["status"] == "produced":
            r["cert"] = o["lean"].split("def EC : G0FCert := ", 1)[1].strip()


def build(secs=3600):
    p = subprocess.run(["timeout", str(secs), "lake", "build", "routecheck"], cwd=ROOT,
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("lake build routecheck failed:\n" + (p.stdout + p.stderr)[-3000:])


def run_one(r, secs, wrong=False):
    st, s, rss, rc, out, err = proclimit.run_limited(
        [str(BIN), "--only", "R5:" + r["id"]] + (["--wrong"] if wrong else []), secs, 6144, cwd=ROOT)
    m = next((LINE.match(l) for l in out.splitlines() if LINE.match(l)), None)
    return st, round(s, 1), (m.group(1), m.group(3), int(m.group(5))) if m else None


def main():
    import run_route_corpus as RC
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--secs", type=int, default=SECS_DEFAULT)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--only")
    a = ap.parse_args()
    if a.selftest:
        selftest()
        return 0
    only = set(a.only.split(",")) if a.only else None
    rows = entries(only)
    ins = print_inputs(rows)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(lambda kr: certify(kr[1], ins[kr[0]]) if ins.get(kr[0], "none").startswith("{")
                    else kr[1].update(toG0F=ins.get(kr[0])), enumerate(rows)))
    for r in rows:
        print(r["line"], "certificate" if r["cert"] else f"no certificate ({r.get('producer') or r.get('toG0F')})",
              file=sys.stderr, flush=True)
    fam = [dict(r, cert=r["cert"] or "⟨[], []⟩") for r in rows]
    if RC.write_routecheck(r5=fam) != 0:
        return 1
    build()
    t0 = time.time()
    got = {}

    def go(r):
        st, s, res = run_one(r, a.secs)
        r["routecheck_secs"] = s
        if st == "timeout":
            r["over_limit"] = True
        elif res is not None:
            got[r["id"]] = res[1]
            r["ms"] = res[2]
        print(r["line"], st, s, res[1] if res else None, file=sys.stderr, flush=True)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(go, rows))
    bad = compare(rows, got)
    if bad:
        print("route5 corpus run STOPPED (nothing recorded):")
        print("\n".join("  " + b for b in bad))
        return 1
    for r in rows:
        r["want"] = got.get(r["id"])
        r["routecheck"] = r["want"] is not None and r.get("ms", 10**9) <= ROUTECHECK_MAX_MS
    fam = [dict(r, cert=r["cert"] or "⟨[], []⟩") for r in rows if r["routecheck"]]
    if RC.write_routecheck(r5=fam) != 0:
        return 1
    build()
    ok, msg = check_family(fam, a.jobs)
    print(msg)
    if not ok:
        return 1
    if only:
        print("--only: nothing recorded")
        return 0
    secs = round(time.time() - t0, 1)
    RC.ROUTE5_RESULTS.write_text(json.dumps(
        {"secs_limit": a.secs, "jobs": a.jobs, "entries": len(rows), "rows": rows},
        indent=1, ensure_ascii=False) + "\n")
    dist = Counter(r["want"] or f"over {a.secs} s" for r in rows)
    tab = "\n".join(f"| {r['file']} | {r['line']} | `{r['integrand']}` | {r['want'] or f'over {a.secs} s'} | "
                    f"{r.get('routecheck_secs')} | {'yes' if r['routecheck'] else 'no'} |" for r in rows)
    RESULTS_MD.write_text(f"""# `routeExpr5` on the genus-0 entries (ADR 0031 amendment R, stage RF-2)

Generated by `scripts/run_route5_corpus.py` (do not edit by hand): the 71 genus-0 entries of
`corpus/g0f_entries.json` through ADR 0008's sugar, empty `pr`, `pr2`, and G0-F's certificate for
exactly `toG0F e` (`scripts/g0f_produce_one.py --input`); each entry run alone through the compiled
`routecheck` (`R5:<id>`) with a per-entry limit of {a.secs} s. A correctness run (no gate lock,
`nice 19`): the times are indicative.

- **Routed reach: {dist.get('g0f integral', 0)} of {len(rows)} `g0f integral`** (each replacing a `rootOverLog` report, by RF9).
- Outcomes: {dict(dist)}.
- In CI's `routecheck` (the R5 family): the {sum(1 for r in rows if r['routecheck'])} entries that finish within
  {ROUTECHECK_MAX_MS // 1000} s; the slower ones are checked here only. {msg}.

| file | line | integrand | `routeExpr5` | seconds | in `routecheck` |
|---|---|---|---|---|---|
{tab}
""")
    print(f"route5: {dist.get('g0f integral', 0)} g0f integral of {len(rows)}; {dict(dist)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
