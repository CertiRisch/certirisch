"""ADR 0044: the log-only parametric Rubi entries through `integrateP` (compiled): a corpus record.

Usage (after `lake build speccorpus`):
    ~/venvs/risch/bin/python -I scripts/run_paramcorpus.py --write-entries RUBI_EXPLOG_DIR
    ~/venvs/risch/bin/python -I scripts/run_paramcorpus.py --run [--field ff|qt] [--par N] [--secs S] [IDS...]
    ~/venvs/risch/bin/python -I scripts/run_paramcorpus.py --selftest

Entries (`corpus/param_entries.json`): Rubi's test suite, chapters "2 Exponentials" and
"3 Logarithms" (GitHub `RuleBasedIntegration/MathematicaSyntaxTestSuite` at commit
`32b79cedb8a5a80e82e6db9f67e9cdf88cf11217`, the pin of `sources/rubi-*`; 12 files, not in the
repository: RUBI_EXPLOG_DIR holds them, flattened), the entries whose integrand
- has symbolic parameters (free symbols other than `x`),
- has a log of an `x`-dependent argument and no exp step (no `exp`, no `x`-dependent exponent, no
  trig or hyperbolic function, no power `b^c` with `c` not an integer unless `b` is `x`-free),
- has no special-function or inverse-trig head, and no radical of an `x`-dependent expression.
There are 490 (ADR 0044 § Reach); `--write-entries` stops otherwise. Each integrand is written as an
`ExprK (QT k)` tree, its parameters (sorted names) as `cvar k i`; an integrand with a radical of a
parameter (`√e`) is recorded with `producer_reject` (6; algebraic over `QT k`, out of scope).
Rubi's antiderivative is "elementary" when it has no special-function head.

`--run --field qt`: one `lake exe speccorpus corpus/param_entries.json ID param` per written entry (ADR 0044's
`integrateP buildS`), N at a time under proclimit (S s, 6,144 MB), **without the gate lock**
(CLAUDE.md rule 12: correctness; the times are not measurements). Stop (exit 1): an
`integral`/`notElementary` answer of the other kind than Rubi's (rule 14), or a failed run (a
nonzero exit that is not a timeout). Records: corpus/param_results.json and corpus/PARAM_RESULTS.md.

`--field ff` (ADR 0047; the default since ADR 0044 amendment A): the same entries through `speccorpus … paramff`, the front end over the flat
field `FQ k` instead of the nested `QT k`; records corpus/param_ff_results.json and
corpus/PARAM_FF_RESULTS.md. The same stops apply.

Untrusted: the selection, the tree producer and this script. Trusted: the Lean run's answer
(ADR 0044 P-S5: `integrateP_sound`).
"""

import argparse
import json
import re
import signal
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402

ENTRIES = ROOT / "corpus" / "param_entries.json"
RESULTS = {"qt": (ROOT / "corpus" / "param_results.json", ROOT / "corpus" / "PARAM_RESULTS.md", "param",
                  "`ExprK (QT k)`", "ADR 0044's integrateP"),
           "ff": (ROOT / "corpus" / "param_ff_results.json", ROOT / "corpus" / "PARAM_FF_RESULTS.md",
                  "paramff", "`ExprK (FQ k)` (ADR 0047's flat field)", "ADR 0044's integrateP over ADR 0047's FQ k")}
EXE = ROOT / ".lake" / "build" / "bin" / "speccorpus"
EXPECTED, EXPECTED_WRITTEN = 490, 484
RSS_MB = 6144
SPECIAL = re.compile(r"\b(Erf|Erfi|Erfc|ExpIntegral\w*|LogIntegral|Gamma|PolyLog|Hypergeometric\w*|"
                     r"AppellF1|Elliptic\w*|FresnelS|FresnelC|SinIntegral|CosIntegral|SinhIntegral|"
                     r"CoshIntegral|Zeta|ProductLog|LerchPhi|Beta|Integrate|Unintegrable|CannotIntegrate|"
                     r"Subst|Defer|Int)\b")
INVERSE = re.compile(r"\bArc\w+\b")


def split_top(s):
    s = s.strip()[1:-1]
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    out.append("".join(cur).strip())
    return out


def rubi_entries(d):
    for path in sorted(Path(d).glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            yield path.name, lineno, p[0], p[3]


class Reject(Exception):
    pass


def log_only(f, sp, x):
    """(log step, no exp step, no x-radical) for the parsed integrand f."""
    if f.has(sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc,
             sp.sinh, sp.cosh, sp.tanh, sp.coth, sp.sech, sp.csch):
        return False
    has_log = False
    for a in sp.preorder_traversal(f):
        if isinstance(a, sp.exp) and a.has(x):
            return False
        if isinstance(a, sp.log) and a.args[0].has(x):
            has_log = True
        if isinstance(a, sp.Pow) and a.has(x):
            if a.exp.has(x):
                return False
            if not a.exp.is_Integer:
                if a.exp.is_Rational:
                    return False          # a radical of an x-dependent expression
                return False              # x^c with c symbolic: an exp step
    return has_log


def tree(e, par, sp, x):
    if e == x:
        return "x"
    if e.is_Rational:
        return ["cst", f"{e.p}/{e.q}"]
    if e.is_Symbol:
        return ["par", par[str(e)]]
    if not e.has(x) and e.is_number:
        raise Reject(f"constant {e}")
    if isinstance(e, sp.Add):
        a = [tree(t, par, sp, x) for t in e.args]
        out = a[0]
        for t in a[1:]:
            out = ["add", out, t]
        return out
    if isinstance(e, sp.Mul):
        out = None
        for f in e.args:
            if isinstance(f, sp.Pow) and f.exp == -1:
                t = ["inv", tree(f.base, par, sp, x)]
            elif f == -1:
                t = ["cst", "-1/1"]
            else:
                t = tree(f, par, sp, x)
            out = t if out is None else ["mul", out, t]
        return out
    if isinstance(e, sp.Pow):
        if not e.exp.is_Integer:
            raise Reject(f"power {e}")
        b = tree(e.base, par, sp, x)
        return ["inv", b] if e.exp == -1 else ["zpow", b, str(int(e.exp))]
    if isinstance(e, sp.log):
        return ["log", tree(e.args[0], par, sp, x)]
    raise Reject(f"head {type(e).__name__}")


def _alarm(*_):
    raise TimeoutError


def write_entries(d):
    import sympy as sp
    from sympy.parsing.mathematica import parse_mathematica
    x = sp.Symbol("x")
    signal.signal(signal.SIGALRM, _alarm)
    rows = []
    for fname, line, fs, Fs in rubi_entries(d):
        if SPECIAL.search(fs) or INVERSE.search(fs):
            continue
        signal.alarm(30)
        try:
            f = parse_mathematica(fs)
            ok = bool(f.free_symbols - {x}) and f.has(x) and log_only(f, sp, x)
        except Exception:  # noqa: BLE001  (a parse error: not an entry)
            ok = False
        finally:
            signal.alarm(0)
        if not ok:
            continue
        names = sorted(str(s) for s in f.free_symbols - {x})
        row = {"id": f"P-{fname.split()[0]}-{line}", "file": fname, "line": line,
               "rubi_integrand": fs, "rubi_antiderivative": Fs, "params": names,
               "k": len(names) - 1, "rubi_elementary": not SPECIAL.search(Fs)}
        try:
            row["e"] = tree(f, {n: i for i, n in enumerate(names)}, sp, x)
        except Reject as ex:
            row["producer_reject"] = str(ex)
        rows.append(row)
    written = sum("e" in r for r in rows)
    if len(rows) != EXPECTED or written != EXPECTED_WRITTEN:
        sys.exit(f"STOP: {len(rows)} entries ({written} written), expected {EXPECTED} ({EXPECTED_WRITTEN})")
    ENTRIES.write_text(json.dumps(rows, indent=0, ensure_ascii=False) + "\n")
    print(f"wrote {len(rows)} entries ({written} as trees) to {ENTRIES.relative_to(ROOT)}")


def parse_out(r):
    status, secs, peak, rc, out = r[0], r[1], r[2], r[3], r[4] or ""
    line = next((ln for ln in out.splitlines() if ln.startswith("{")), None)
    return rc, (json.loads(line) if line else None), status, round(secs, 1), round(peak)


def kind_of(answer):
    return answer.split(" (")[0] if answer else None


def run(par, secs, ids, field="ff"):
    results_json, results_md, mode, _, about = RESULTS[field]
    proclimit.gate_lock("run_paramcorpus.py --run", take=False)
    entries = json.loads(ENTRIES.read_text())
    todo = [e for e in entries if "e" in e and (not ids or e["id"] in ids)]

    def one(e):
        return e, parse_out(proclimit.run_limited_rusage(
            [str(EXE), str(ENTRIES), e["id"], mode], secs, rss_mb=RSS_MB, cwd=ROOT))
    with ThreadPoolExecutor(par) as ex:
        res = list(ex.map(one, todo))
    rows, problems = [], []
    for e, (rc, js, status, s, mb) in res:
        ans = js["answer"] if js else None
        k = kind_of(ans)
        rows.append({"id": e["id"], "k": e["k"], "rubi_integrand": e["rubi_integrand"],
                     "rubi_elementary": e["rubi_elementary"], "status": status, "rc": rc,
                     "secs": s, "peak_rss_mb": mb, "answer": ans})
        if status == "ok" and rc != 0:
            problems.append(f"{e['id']}: run failed (rc {rc})")
        elif k == "integral" and not e["rubi_elementary"] or k == "notElementary" and e["rubi_elementary"]:
            problems.append(f"{e['id']}: STOP: {k} against Rubi's {'elementary' if e['rubi_elementary'] else 'special'} answer")
        elif k in ("unknown", "invalidTower") or (ans or "").startswith("refused"):
            problems.append(f"{e['id']}: {ans}")
    results_json.write_text(json.dumps({"about": f"{about} on the log-only parametric Rubi "
                                        f"entries (scripts/run_paramcorpus.py; correctness, no lock, {secs} s)",
                                        "entries": rows, "problems": problems},
                                       indent=1, ensure_ascii=False) + "\n")
    write_md(entries, rows, problems, secs, field)
    n_int = sum(kind_of(r["answer"]) == "integral" for r in rows)
    n_ne = sum(kind_of(r["answer"]) == "notElementary" for r in rows)
    print(f"{n_int + n_ne} of {len(rows)} answered ({n_int} integral, {n_ne} notElementary); "
          f"{sum(r['status'] == 'timeout' for r in rows)} timeouts; problems {len(problems)}")
    for p in problems:
        print("  " + p)
    return 1 if problems else 0


def write_md(entries, rows, problems, secs, field="qt"):
    results_json, results_md, mode, trees, _ = RESULTS[field]
    ks = sorted({r["k"] for r in rows})
    title = ("# ADR 0044: the log-only parametric Rubi entries through `integrateP` (compiled)" if field == "qt"
             else "# ADR 0047: the log-only parametric Rubi entries through `integrateP` over `FQ k` (compiled)")
    L = [title, "",
         f"Generated by `scripts/run_paramcorpus.py --run` (correctness: no gate lock; times are not "
         f"measurements; proclimit {secs} s, {RSS_MB} MB). Entries: `corpus/param_entries.json` "
         f"({len(entries)}; {sum('e' in e for e in entries)} written as {trees} trees, "
         f"{sum('producer_reject' in e for e in entries)} with a radical of a parameter, out of scope). "
         f"Runner: `lake exe speccorpus FILE ID {mode}` (`integrateP buildS`, ADR 0044 P-D6). Full "
         f"record: `{results_json.relative_to(ROOT)}`.", "",
         "| parameters | entries | `integral` | `notElementary` | timeout | answers agreeing with Rubi's kind |",
         "|---|---|---|---|---|---|"]
    for k in ks:
        rr = [r for r in rows if r["k"] == k]
        a = [r for r in rr if r["answer"]]
        agree = sum((kind_of(r["answer"]) == "integral") == r["rubi_elementary"] for r in a)
        L.append(f"| {k + 1} | {len(rr)} | {sum(kind_of(r['answer']) == 'integral' for r in rr)} | "
                 f"{sum(kind_of(r['answer']) == 'notElementary' for r in rr)} | "
                 f"{sum(r['status'] == 'timeout' for r in rr)} | {agree} of {len(a)} |")
    L += ["", f"**Problems:** {len(problems)}" + ("" if not problems else ": " + "; ".join(problems)), "",
          "| id | integrand | answer | s |", "|---|---|---|---|"]
    for r in rows:
        if r["answer"]:
            L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {r['answer']} | {r['secs']} |")
    results_md.write_text("\n".join(L) + "\n")


def selftest():
    import sympy as sp
    from sympy.parsing.mathematica import parse_mathematica
    x = sp.Symbol("x")
    fails = 0

    def expect(name, cond):
        nonlocal fails
        if not cond:
            fails += 1
            print("FAIL", name)
    # the selection: honest log-only entries in, exp steps / radicals / no-log out (negative controls)
    expect("x^3 Log[c x] is log-only", log_only(parse_mathematica("x^3*Log[c*x]"), sp, x))
    expect("E^(a x) Log[x] is not (an exp step)", not log_only(parse_mathematica("E^(a*x)*Log[x]"), sp, x))
    expect("x^m Log[x] is not (a symbolic power)", not log_only(parse_mathematica("x^m*Log[x]"), sp, x))
    expect("Sqrt[x] Log[c x] is not (a radical)", not log_only(parse_mathematica("Sqrt[x]*Log[c*x]"), sp, x))
    expect("Sin[a x] Log[x] is not (trig)", not log_only(parse_mathematica("Sin[a*x]*Log[x]"), sp, x))
    expect("a x is not (no log)", not log_only(parse_mathematica("a*x"), sp, x))
    # the tree: parameters by index, a radical of a parameter refused
    t = tree(parse_mathematica("Log[c*x]/x"), {"c": 0}, sp, x)
    expect("tree has the parameter", json.dumps(t).count('["par", 0]') == 1)
    try:
        tree(parse_mathematica("Sqrt[e]*Log[x]"), {"e": 0}, sp, x)
        expect("a radical of a parameter is refused", False)
    except Reject:
        pass
    # the record's classifier
    rc, js, *_ = parse_out(("ok", 1.0, 10, 0, "progress x\n{\"answer\": \"integral (n = 1)\"}\n", "", 1.0))
    expect("parse_out reads the JSON line", js and kind_of(js["answer"]) == "integral")
    rc, js, *_ = parse_out(("timeout", 120.0, 10, -9, "", "", 1.0))
    expect("parse_out: a timeout has no answer", js is None)
    print(f"selftest: {fails} failures")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write-entries", metavar="RUBI_EXPLOG_DIR")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--par", type=int, default=6)
    ap.add_argument("--secs", type=int, default=120)
    ap.add_argument("--field", choices=["qt", "ff"], default="ff",
                    help="ff (default; ADR 0044 amendment A): ADR 0047's FQ k (mode paramff); "
                         "qt: ADR 0039's QT k (mode param)")
    ap.add_argument("ids", nargs="*")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    if a.write_entries:
        write_entries(a.write_entries)
    if a.run:
        sys.exit(run(a.par, a.secs, a.ids, a.field))


if __name__ == "__main__":
    main()
