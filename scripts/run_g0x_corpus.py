"""ADR 0028, stage X5: run G0X (`Risch.NLM.runG0X`, standalone, no routing) on the exp/log corpus.

Usage:
    python3 -I scripts/run_g0x_corpus.py [--selftest] [--secs S]

1. Every entry of corpus/explog.json and corpus/explog_excluded.json with an expression `expr`
   (the JSON tree of Scripts/ExpCorpus.lean's `parseSugar`) becomes a Lean `Sugar` term. Numeric
   exponents are decided by the library's own `Risch.Build.parseNum` at run time (as `parseSugar`
   does), so this script and the Lean side cannot disagree on them.
2. One generated Lean file desugars each term with `Risch.Build.desugar` (the library's sugar,
   untrusted) and runs `runG0X` on the result; `lake env lean` prints each verdict
   (`integral`, `notElementary`, or `refused: ...`). An `integral` verdict is the chain's
   certificate after its exact identity check in Q(x)(t) (X-S3); X-S7 makes every answer sound.
3. The comparison (ADR 0028, section 7 "Corpus impact", signed off 2026-11-14; rule 14): the 16
   G0X entries must be answered as the table says (10 `integral`, 6 `notElementary`, Rubi's answer
   kinds), and every other entry must be refused. **Any flip, any table entry not answered, and
   any answer outside the table stops the run** (exit 1) before anything is written (stop
   triggers 3 and 4 of ADR 0028).
4. Results: corpus/g0x_results.json and corpus/G0X_RESULTS.md.

Corpus and correctness runs never take the gate lock (CLAUDE.md rule 12, lead 2026-11-11); the
Lean run has a time limit (`--secs`, default 900 s). `--selftest` runs the comparison's negative
controls (rule 9) and exits.
"""

import argparse
import json
import sys
import tempfile
import time
from pathlib import Path
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
CORPORA = [ROOT / "corpus" / "explog.json", ROOT / "corpus" / "explog_excluded.json"]
RESULTS_JSON = ROOT / "corpus" / "g0x_results.json"
RESULTS_MD = ROOT / "corpus" / "G0X_RESULTS.md"
SCRATCH = Path.home() / "scratch"

# ADR 0028, section 7 "Corpus impact" (signed off 2026-11-14): the expected answers.
EXPECTED = {f"R-exp-{n}": "integral"
            for n in (1226, 1243, 1244, 1245, 1250, 1253, 1254, 1257, 1258, 1295)}
EXPECTED.update({f"R-exp-{n}": "notElementary" for n in (1246, 1247, 1248, 1251, 1255, 1266)})


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def sugar(j):
    """The Lean `Sugar` term for a JSON tree (mirrors Scripts/ExpCorpus.lean `parseSugar`)."""
    if isinstance(j, str):
        return "Sugar.x" if j == "x" else f"(Sugar.num {lean_str(j)})"
    if isinstance(j, (int, float)):
        return f"(Sugar.num {lean_str(str(j))})"
    op, args = j[0], j[1:]
    if op in ("+", "*"):
        acc = sugar(args[0])
        for y in args[1:]:
            acc = f"(Sugar.{'add' if op == '+' else 'mul'} {acc} {sugar(y)})"
        return acc
    if op == "-" and len(args) == 2:
        return f"(Sugar.sub {sugar(args[0])} {sugar(args[1])})"
    if op == "/" and len(args) == 2:
        return f"(Sugar.div {sugar(args[0])} {sugar(args[1])})"
    if op in ("neg", "inv", "sqrt", "exp", "log") and len(args) == 1:
        return f"(Sugar.{op} {sugar(args[0])})"
    if op == "^" and len(args) == 2:
        c = args[1]
        cs = c if isinstance(c, str) else (str(c) if isinstance(c, (int, float)) else "")
        return f"(mkPow {sugar(args[0])} {lean_str(cs)} {sugar(c)})"
    if len(args) == 1:
        return f"(Sugar.fn {lean_str(op)} {sugar(args[0])})"
    raise ValueError(f"bad node {op}")


def entries():
    out = []
    for f in CORPORA:
        for e in json.load(open(f)):
            if e.get("expr") is not None:
                out.append((e["id"], e["expr"], e.get("f_sympy", "")))
    return out


def lean_file(es):
    lines = ["import Risch", "open Risch.Build Risch.NLM", "",
             "def mkPow (a : Sugar) (cs : String) (c : Sugar) : Sugar :=",
             "  match parseNum cs with",
             "  | some q => .pow a q",
             "  | none => .powE a c", "",
             "def run1 (id : String) (s : Sugar) : String :=",
             "  match desugar s with",
             "  | .ok p => id ++ \"\\t\" ++ (runG0X p.expr).verdict",
             "  | .error m => id ++ \"\\tparse error: \" ++ m", ""]
    for eid, ex, _ in es:
        lines.append(f"#eval IO.println (run1 {lean_str(eid)} {sugar(ex)})")
    return "\n".join(lines) + "\n"


def compare(results):
    """The rows that stop the run: flips, lost table entries, answers outside the table."""
    bad = []
    for eid, exp in EXPECTED.items():
        got = results.get(eid)
        if got is None:
            bad.append(f"MISSING {eid}: expected {exp}, not in the corpus run")
        elif got != exp:
            kind = "FLIP" if got in ("integral", "notElementary") else "LOST"
            bad.append(f"{kind} {eid}: expected {exp}, got {got}")
    for eid, got in results.items():
        if eid not in EXPECTED and not got.startswith("refused"):
            bad.append(f"UNEXPECTED {eid}: {got} (not in ADR 0028's table)")
    return bad


def selftest():
    honest = {**EXPECTED, "R-exp-1": "refused: not in G0X (toG0X)"}
    assert compare(honest) == [], compare(honest)
    cases = {
        "a flip (integral -> notElementary)": {**honest, "R-exp-1226": "notElementary"},
        "a flip (notElementary -> integral)": {**honest, "R-exp-1246": "integral"},
        "a table entry refused": {**honest, "R-exp-1243": "refused: identity check"},
        "a table entry missing": {k: v for k, v in honest.items() if k != "R-exp-1295"},
        "an answer outside the table": {**honest, "R-exp-1": "integral"},
        "a notElementary outside the table": {**honest, "R-log-5": "notElementary"},
    }
    for name, res in cases.items():
        assert compare(res), f"selftest: {name} was not rejected"
    print(f"selftest passed: the honest results pass, {len(cases)} negative controls rejected")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--secs", type=int, default=900)
    args = ap.parse_args()
    if args.selftest:
        selftest()
        return 0
    es = entries()
    work = Path(tempfile.mkdtemp(prefix="g0x_corpus-", dir=SCRATCH))
    lf = work / "G0XCorpus.lean"
    lf.write_text(lean_file(es))
    t0 = time.time()
    p = proclimit.run_lean(["timeout", str(args.secs), "lake", "env", "lean", str(lf)], cwd=ROOT)
    secs = time.time() - t0
    results = {}
    for line in p.stdout.splitlines():
        if "\t" in line:
            eid, v = line.split("\t", 1)
            results[eid] = v
    if p.returncode != 0 or len(results) != len(es):
        print(f"Lean run failed (exit {p.returncode}, {len(results)}/{len(es)} verdicts); "
              f"files kept in {work}")
        print(p.stderr[-3000:])
        return 1
    bad = compare(results)
    if bad:
        print("G0X corpus run STOPPED (nothing written):")
        for b in bad:
            print("  " + b)
        print(f"files kept in {work}")
        return 1
    answered = {k: v for k, v in results.items() if not v.startswith("refused")}
    RESULTS_JSON.write_text(json.dumps(
        {"secs": round(secs, 1), "entries": len(es),
         "results": [{"id": eid, "verdict": results[eid], "f_sympy": fs} for eid, _, fs in es]},
        indent=1, ensure_ascii=False) + "\n")
    rows = "\n".join(f"| {eid} | `{fs}` | {results[eid]} | {EXPECTED[eid]} |"
                     for eid, _, fs in es if eid in EXPECTED)
    n_int = sum(1 for v in answered.values() if v == "integral")
    n_ne = sum(1 for v in answered.values() if v == "notElementary")
    RESULTS_MD.write_text(f"""# G0X corpus results (ADR 0028, stage X5)

Generated by `scripts/run_g0x_corpus.py`: `Risch.NLM.runG0X` (standalone, no routing) on every
entry of `corpus/explog.json` and `corpus/explog_excluded.json` with an expression
({len(es)} entries), through the library's sugar (`Risch.Build.desugar`). {len(answered)} answered
({n_int} `integral`, {n_ne} `notElementary`); every other entry refused (not in G0X). All answers
agree with ADR 0028's table (section 7; Rubi's answer kinds). Lean run: {secs:.1f} s.

| entry | integrand | runG0X | expected (ADR 0028 §7) |
|---|---|---|---|
{rows}
""")
    print(f"G0X corpus run: {len(answered)} answered ({n_int} integral, {n_ne} notElementary), "
          f"{len(es) - len(answered)} refused, all as ADR 0028's table; {secs:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
