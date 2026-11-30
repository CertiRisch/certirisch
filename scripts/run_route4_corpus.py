"""ADR 0028 amendment R, stage R2: `routeExpr4` on the exp/log corpus, `routeExpr3` beside it.

Usage:
    python3 -I scripts/run_route4_corpus.py [--jobs J] [--secs S]
    python3 -I scripts/run_route4_corpus.py --selftest

1. The entries: every entry of corpus/explog.json and corpus/explog_excluded.json with an
   expression (the 260 of ADR 0028's X5 run, `scripts/run_g0x_corpus.py`). An entry that the
   routed corpus run (ADR 0017, `corpus/route2_conservativity.json`) kept a per-entry file for
   is run with that file's `e` and its recorded producers `pr`, `pr2` (56 entries, with real
   `routeExpr2` verdicts); every other entry through the library's sugar with empty producers
   (`r4s`). On the 16 G0X entries the producers cannot matter (RR14).
2. The R4 family of the compiled routed check `routecheck` (ADR 0017 T3; lead's decision 3 of
   amendment R): one check per entry, `r4 pr pr2 e` = `routeExpr3`'s verdict and whether its
   answer is a report, beside `routeExpr4`'s verdict and its constructor (`base` or `g0x`). The
   generator is `run_route_corpus.py --write-routecheck`; this script first writes the family
   with unknown expectations, builds `routecheck`, runs `routecheck --prefix R4:` and reads the
   computed answers.
3. **The comparison stops the run (exit 1, nothing written)** on (amendment R's stop triggers 2-4):
   - an entry outside the 16 where `routeExpr4` differs from `routeExpr3` (verdict, or `g0x`);
   - one of the 16 not answered through `g0x` as ADR 0028's table says, or with a `routeExpr3`
     verdict;
   - a `g0x` answer replacing anything but a report (review L-4);
   - a parse error, or an entry missing from the run.
4. Then the computed answers are recorded as the family's expectations (corpus/route4_results.json,
   with each producer file's SHA-256), the modules regenerated, `routecheck` rebuilt, and
   `routecheck --prefix R4:` must pass every check and `routecheck --wrong --prefix R4:` must fail
   every one (rule 9). Results: corpus/route4_results.json and corpus/ROUTE4_RESULTS.md.

Corpus and correctness runs never take the gate lock (lead, 2026-11-11); every command has a time
limit (`--secs`, default 1800 s). `--selftest` runs the comparison's negative controls and exits.
Untrusted: the translation, the producers and this script. Trusted: the Lean run's answer.
"""
import argparse
import hashlib
import json
import re
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402
import run_g0x_corpus as G  # noqa: E402
import run_route_corpus as RC  # noqa: E402

ROOT = RC.ROOT
CONS = ROOT / "corpus" / "route2_conservativity.json"
RESULTS_MD = ROOT / "corpus" / "ROUTE4_RESULTS.md"
BIN = ROOT / ".lake" / "build" / "bin" / "routecheck"
LINE = re.compile(r"^(PASS|FAIL) R4:(\S+): got (.*), expected (.*) \((\d+) ms\)$")
ANS = re.compile(r"^v3 (integral|notElementary|none) (report|other) \| "
                 r"v4 (integral|notElementary|none) (base|g0x)$")


def compare(got):
    """got: id -> the computed `r4` string. The rows that stop the run."""
    bad = []
    for eid in sorted(set(G.EXPECTED) - set(got)):
        bad.append(f"MISSING {eid}")
    for eid, a in sorted(got.items()):
        m = ANS.match(a)
        if not m:
            bad.append(f"UNREADABLE {eid}: {a}")
            continue
        v3, rep, v4, via = m.groups()
        if via == "g0x" and rep != "report":
            bad.append(f"NOT A REPORT {eid}: g0x replaced a routeExpr3 answer that is not a report")
        if eid in G.EXPECTED:
            exp = G.EXPECTED[eid]
            if v3 != "none":
                bad.append(f"ROUTE3 VERDICT {eid}: {v3}")
            if (v4, via) != (exp, "g0x"):
                kind = "FLIP" if v4 in ("integral", "notElementary") and v4 != exp else "LOST"
                bad.append(f"{kind} {eid}: expected {exp} via g0x, got {v4} via {via}")
        elif (v4, via) != (v3, "base"):
            bad.append(f"CHANGED {eid}: routeExpr3 {v3}, routeExpr4 {v4} via {via}")
    return bad


def selftest():
    honest = {k: f"v3 none report | v4 {v} g0x" for k, v in G.EXPECTED.items()}
    honest.update({"R-exp-1": "v3 integral other | v4 integral base",
                   "R-log-5": "v3 none report | v4 none base"})
    assert compare(honest) == [], compare(honest)
    k1, k2 = "R-exp-1226", "R-exp-1246"
    cases = {
        "a flip on the 16": {**honest, k1: "v3 none report | v4 notElementary g0x"},
        "a lost entry of the 16": {**honest, k2: "v3 none report | v4 none base"},
        "one of the 16 missing": {k: v for k, v in honest.items() if k != k1},
        "a routeExpr3 verdict on the 16": {**honest, k1: "v3 integral other | v4 integral base"},
        "g0x replacing a non-report": {**honest, k2: "v3 none other | v4 notElementary g0x"},
        "a changed verdict outside the 16": {**honest, "R-exp-1": "v3 integral other | v4 none base"},
        "a new answer outside the 16": {**honest, "R-log-5": "v3 none report | v4 integral g0x"},
        "a parse error": {**honest, "R-log-5": "parse error: bad"},
    }
    for name, rows in cases.items():
        assert compare(rows), f"selftest: {name} not rejected"
    print(f"selftest passed: honest rows pass, {len(cases)} negative controls rejected")


def run(cmd, secs):
    """routecheck (compiled Lean) under the Lean memory cap, with timeout(1)'s exit 124."""
    return proclimit.run_lean(["timeout", str(secs)] + cmd, cwd=ROOT)


def routecheck_r4(jobs, secs, wrong=False):
    p = proclimit.run_lake_build(["routecheck"], cwd=ROOT, timeout=secs)
    if p.returncode != 0:
        print("lake build routecheck failed:\n" + (p.stdout + p.stderr)[-3000:])
        return None, None
    t0 = time.time()
    p = run([str(BIN), "--prefix", "R4:", "--jobs", str(jobs)] + (["--wrong"] if wrong else []), secs)
    out = {}
    for line in p.stdout.splitlines():
        m = LINE.match(line)
        if m:
            out[m.group(2)] = (m.group(1), m.group(3), int(m.group(5)))
    return p, (out, time.time() - t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--secs", type=int, default=1800)
    a = ap.parse_args()
    if a.selftest:
        selftest()
        return 0
    files = {r["id"]: r["routed"]["file"] for r in json.loads(CONS.read_text())
             if r.get("routed") and r["routed"].get("file")}
    rows = []
    for eid, ex, fs in G.entries():
        f = files.get(eid)
        rows.append({"id": eid, "f_sympy": fs, "file": f, "sugar": None if f else G.sugar(ex),
                     "sha256": hashlib.sha256(Path(f).read_bytes()).hexdigest() if f else None,
                     "want": None})
    if RC.write_routecheck(r4=rows) != 0:
        return 1
    p, res = routecheck_r4(a.jobs, a.secs)
    if res is None:
        return 1
    out, secs = res
    got = {k: v[1] for k, v in out.items()}
    bad = compare(got) + [f"MISSING {r['id']}" for r in rows if r["id"] not in got
                          and r["id"] not in G.EXPECTED]
    if bad:
        print("route4 corpus run STOPPED (nothing recorded):")
        print("\n".join("  " + b for b in bad))
        print((p.stderr or "")[-2000:])
        return 1
    for r in rows:
        r["want"], r["ms"] = got[r["id"]], out[r["id"]][2]
    if RC.write_routecheck(r4=rows) != 0:
        return 1
    p, (out2, secs2) = routecheck_r4(a.jobs, a.secs)
    if p.returncode != 0 or len(out2) != len(rows) or any(v[0] != "PASS" for v in out2.values()):
        print(f"routecheck --prefix R4: did not pass every check (exit {p.returncode})")
        return 1
    pw, (outw, _) = routecheck_r4(a.jobs, a.secs, wrong=True)
    if pw.returncode != 0 or len(outw) != len(rows) or any(v[0] != "FAIL" for v in outw.values()):
        print(f"routecheck --wrong --prefix R4: did not fail every check (exit {pw.returncode})")
        return 1
    RC.ROUTE4_RESULTS.write_text(json.dumps(
        {"secs": round(secs2, 1), "jobs": a.jobs, "entries": len(rows), "rows": rows},
        indent=1, ensure_ascii=False) + "\n")
    n_file = sum(1 for r in rows if r["file"])
    v3s = {}
    for r in rows:
        v3s[r["want"].split(" | ")[0]] = v3s.get(r["want"].split(" | ")[0], 0) + 1
    tab = "\n".join(f"| {r['id']} | `{r['f_sympy']}` | `{r['want'].replace('|', chr(92) + '|')}` |" for r in rows
                    if r["id"] in G.EXPECTED)
    dist = "\n".join(f"| {k} | {v} |" for k, v in sorted(v3s.items()))
    slow = sorted(rows, key=lambda r: -r["ms"])[:3]
    RESULTS_MD.write_text(f"""# `routeExpr4` on the exp/log corpus (ADR 0028 amendment R, stage R2)

Generated by `scripts/run_route4_corpus.py`: the R4 family of the compiled routed check
`routecheck` ({len(rows)} checks: every entry of `corpus/explog.json` and `corpus/explog_excluded.json`
with an expression; {n_file} with their recorded routed producers, the rest through the sugar with
empty producers). Each check computes `routeExpr3`'s verdict and whether its answer is a report,
beside `routeExpr4`'s verdict and constructor; the expectations below are recorded, and local CI's
`routecheck` step re-checks all of them.

Outcome: on the {len(rows) - 16} entries outside ADR 0028's table, `routeExpr4` is `routeExpr3`'s
answer (`base`, same verdict); on the 16, `routeExpr3` has no verdict (a report) and `routeExpr4`
answers through `g0x` as the table says ({sum(1 for v in G.EXPECTED.values() if v == 'integral')}
`integral`, {sum(1 for v in G.EXPECTED.values() if v == 'notElementary')} `notElementary`). No
`g0x` answer replaces anything but a report. Compiled run: {secs2:.1f} s, {a.jobs} jobs (slowest:
{", ".join(f"{r['id']} {r['ms']} ms" for r in slow)}); `routecheck --wrong --prefix R4:` failed all
{len(rows)} (negative control).

`routeExpr3`'s answers over the corpus:

| `routeExpr3` (verdict, report or not) | entries |
|---|---|
{dist}

The 16 G0X entries:

| entry | integrand | `r4` |
|---|---|---|
{tab}
""")
    print(f"route4: {len(rows)} entries; 16/16 through g0x as ADR 0028's table; the other "
          f"{len(rows) - 16} unchanged from routeExpr3; routecheck R4 family passes ({secs2:.1f} s) "
          f"and its --wrong control fails all {len(rows)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
