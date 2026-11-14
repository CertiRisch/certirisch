"""Run the exp/log corpus from expressions (ADR 0008 S6: T3, and T2b re-measured).

Usage (after `lake build expcorpus` and `scripts/make_expcorpus.py --exprs-only`):
    ~/venvs/risch/bin/python -I scripts/run_expr_corpus.py [--secs S] [--only ID,...] [--selftest]

For every entry of corpus/explog.json (accepted) and corpus/explog_excluded.json (excluded) with
an expression `expr`: `.lake/build/bin/expcorpus expr FILE ID` parses it (the sugar:
`Risch.Build.desugar`), runs `integrateExpr` (ADR 0008's builder, the checker, then `risch` on the
computed tower and value) and prints the answer, the computed tower, the sugar's obligations, and
the builder's and the checker's times; under scripts/proclimit.py (`--secs`, default 300 s; 4 GB).
Each `integral` answer without a RootSum is checked independently: `v + Σ c log u`, with each
`tᵢ` replaced by its exp/log from the **computed** tower, is differentiated by SymPy and compared
numerically with the source integrand `f_sympy` (so the sugar is checked too).

The comparison (ADR 0008, T3 and "Rule 14"), for accepted entries, against the expected answer
and the recorded answer on SymPy's tower (corpus/explog_results.json):
* `T3 FLIP`: a definite answer differs from the recorded one (`integral` vs `notElementary`);
* `T3 WRONG`: a definite answer differs from the expected one (except `integral` against a
  presumed `notElementary`, as run_expcorpus.py), or an `integral` answer fails the check;
* `T3 LOST`: the recorded answer was definite and this one is not, except the recorded rule-14
  changes (`RECORDED`: R-exp-1183 and R-exp-1184 become an `expPair` report);
* `recorded rule 14`: one of those, as recorded.
Excluded entries are listed with their outcome (a report kind, mostly). T2b (ADR 0008): the
builder over 60 s, or over 10× the checker with at least 1 s of building.

Results: corpus/explog_expr_results.json and the summary corpus/EXPLOG_EXPR.md. Exit 0 when no
T3 row, 1 otherwise, 2 on a failed selftest.
"""
import argparse
import json
import multiprocessing as mp
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402
import run_expcorpus as rex  # noqa: E402
from sympy import Float, Rational, diff, exp, log, nsimplify, sympify  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ACCEPTED = ROOT / "corpus" / "explog.json"
EXCLUDED = ROOT / "corpus" / "explog_excluded.json"
EXE = ROOT / ".lake" / "build" / "bin" / "expcorpus"
x = rex.x
RSS_MB = 4096
# ADR 0008, "Rule 14": the recorded changes (the base e^x is not a subterm; rescaling deferred)
RECORDED = {"R-exp-1183": ("report", "expPair"), "R-exp-1184": ("report", "expPair")}
DEFINITE = ("integral", "notElementary")


def run_one(file, eid, secs):
    st, t, rss, rc, out, err = proclimit.run_limited(
        [str(EXE), "expr", str(file), eid], secs, RSS_MB, cwd=ROOT)
    base = {"secs": round(t, 2), "rss_mb": round(rss)}
    if st != "ok":
        return {"outcome": st, **base}
    if rc != 0:
        return {"outcome": "runnerError", "detail": err.strip()[:300], **base}
    return {**json.loads(out.strip().splitlines()[-1]), **base}


def tower_gens(tower):
    """The computed tower's generators, from the printed steps (`showLvl` strings)."""
    gens = []
    for kind, s in tower:
        a = rex.lvl_expr(s, gens)
        gens.append(exp(a) if kind == "exp" else log(a))
    return gens


def source(f_sympy):
    """The source integrand, with each float read as the exact decimal it prints as (as the
    parser reads it, `Risch.Build.parseNum`; a binary float fails the 10⁻²⁰ check)."""
    f = sympify(f_sympy, locals={"x": x})
    return f.xreplace({fl: nsimplify(repr(float(fl)), rational=True) for fl in f.atoms(Float)})


def check(f_sympy, res):
    gens = tower_gens(res["tower"])
    F = rex.lvl_expr(res["v"], gens)
    for c, u in res["logs"]:
        F += Rational(c) * log(rex.lvl_expr(u, gens))
    return rex.close(diff(F, x), source(f_sympy))


def classify(entry, rec, res):
    """T3 rows for an accepted entry: `rec` is the recorded run (corpus/explog_results.json)."""
    out = []
    o, r, ex = res["outcome"], rec["outcome"], entry["expected"]
    if o in DEFINITE and r in DEFINITE and o != r:
        out.append(f"T3 FLIP: recorded {r}, now {o}")
    if o in DEFINITE and o != ex and not (entry["strength"] == "presumed" and o == "integral"):
        out.append(f"T3 WRONG: expected {ex} ({entry['strength']}), now {o}")
    if o == "integral" and res.get("check") is False:
        out.append("T3 WRONG: the antiderivative fails the independent check")
    if r in DEFINITE and o not in DEFINITE:
        want = RECORDED.get(entry["id"])
        if want and (o, res.get("kind")) == want:
            out.append(f"recorded rule 14: {r} -> {o} {res.get('kind')}")
        else:
            out.append(f"T3 LOST: recorded {r}, now {o} {res.get('kind', res.get('msg', ''))}")
    return out


def t2b(res):
    b, c = res.get("build_ms"), res.get("check_ms")
    if b is None:
        return False
    return b > 60000 or (b >= 1000 and b > 10 * max(c, 1))


def selftest(accepted):
    """Negative controls (CLAUDE.md rules 9, 9b): the check rejects forged answers, and the
    classifier flags flips, losses and unrecorded rule-14 changes; honest rows pass."""
    by = {e["id"]: e for e in accepted}
    fails = []

    def expect(name, got, want):
        if got != want:
            fails.append(f"{name}: got {got}, want {want}")

    e = by["X-expx-1x"]
    res = run_one(ACCEPTED, e["id"], 120)
    expect("X-expx-1x answers integral", res["outcome"], "integral")
    expect("honest X-expx-1x", check(e["f_sympy"], res), True)
    expect("v + x", check(e["f_sympy"], {**res, "v": f"({res['v']}) + x"}), False)
    expect("v = 0, no logs", check(e["f_sympy"], {**res, "v": "0", "logs": []}), False)
    expect("another integrand", check("exp(x)", res), False)
    # the right v over another tower (t1 = log x instead of the computed exp)
    expect("wrong tower", check(e["f_sympy"], {**res, "tower": [["log", "x"]]}), False)
    e = by["H-exp-x-plus-logx"]
    res = run_one(ACCEPTED, e["id"], 120)
    expect("H-exp-x-plus-logx's hand tower", [k for k, _ in res.get("tower", [])], ["log", "exp"])
    expect("honest H-exp-x-plus-logx", check(e["f_sympy"], res), True)
    e = by["R-exp-302"]
    res = run_one(ACCEPTED, e["id"], 120)
    expect("honest R-exp-302 (a float, -0.1)", check(e["f_sympy"], res), True)
    expect("R-exp-302's v against -0.11", check("x*exp(-0.11*x)", res), False)
    ent = {"id": "Z", "expected": "integral", "strength": "verified"}
    expect("flip", any(i.startswith("T3 FLIP") for i in
                       classify(ent, {"outcome": "integral"}, {"outcome": "notElementary"})), True)
    expect("lost to a report", any(i.startswith("T3 LOST") for i in
           classify(ent, {"outcome": "integral"}, {"outcome": "report", "kind": "expPair"})), True)
    expect("lost to a timeout", any(i.startswith("T3 LOST") for i in
           classify(ent, {"outcome": "integral"}, {"outcome": "timeout"})), True)
    expect("failed check", any(i.startswith("T3 WRONG") for i in
           classify(ent, {"outcome": "integral"}, {"outcome": "integral", "check": False})), True)
    rec = {"id": "R-exp-1183", "expected": "integral", "strength": "verified"}
    expect("recorded change as recorded", classify(
        rec, {"outcome": "integral"}, {"outcome": "report", "kind": "expPair"}),
        ["recorded rule 14: integral -> report expPair"])
    expect("recorded entry, another report kind", any(i.startswith("T3 LOST") for i in classify(
        rec, {"outcome": "integral"}, {"outcome": "report", "kind": "rootOverLog"})), True)
    expect("honest agreement", classify(ent, {"outcome": "integral"},
                                        {"outcome": "integral", "check": True}), [])
    expect("T2b over 60 s", t2b({"build_ms": 60001, "check_ms": 60001}), True)
    expect("T2b 10x", t2b({"build_ms": 1001, "check_ms": 100}), True)
    expect("T2b fast", t2b({"build_ms": 999, "check_ms": 1}), False)
    for f in fails:
        print("SELFTEST FAIL", f)
    n = 20
    print(f"selftest: {n - len(fails)} of {n} controls behave as expected")
    return not fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", type=float, default=300)
    ap.add_argument("--only", default="")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--no-lock", action="store_true",
                    help="correctness mode: do not take the gate lock; times are not measurements")
    a = ap.parse_args()
    # wait for a running gate, unless --no-lock (CLAUDE.md rule 12)
    proclimit.gate_lock("run_expr_corpus", take=not a.no_lock)
    accepted = json.loads(ACCEPTED.read_text())
    excluded = json.loads(EXCLUDED.read_text())
    if not selftest(accepted):
        return 2
    if a.selftest:
        return 0
    recorded = {r["id"]: r["ours"] for r in
                json.loads((ROOT / "corpus" / "explog_results.json").read_text())}
    only = set(a.only.split(",")) if a.only else None
    out = ROOT / "corpus" / "explog_expr_results.json"
    prev = {r["id"]: r for r in json.loads(out.read_text())} if only and out.exists() else {}
    rows = []
    for group, file, entries in (("accepted", ACCEPTED, accepted), ("excluded", EXCLUDED, excluded)):
        for e in entries:
            if only is not None and e["id"] not in only:
                if e["id"] in prev:
                    rows.append(prev[e["id"]])
                continue
            if "expr" not in e:
                rows.append({"id": e["id"], "group": group, "skipped": e.get("expr_skip", ""),
                             "issues": []})
                continue
            res = run_one(file, e["id"], a.secs)
            if res["outcome"] == "integral" and res.get("roots", 0) == 0:
                r = rex.limited(check, e["f_sympy"], res, secs=rex.SYMPY_SECS)
                res["check"] = r if isinstance(r, bool) else None
            row = {"id": e["id"], "group": group, "res": res}
            if group == "accepted":
                row["expected"] = e["expected"]
                row["recorded"] = recorded[e["id"]]["outcome"]
                row["issues"] = classify(e, recorded[e["id"]], res)
            else:
                row["issues"] = []
            row["t2b"] = t2b(res)
            rows.append(row)
            print(e["id"], res["outcome"], res.get("kind", ""), res["secs"],
                  "; ".join(row["issues"]), file=sys.stderr, flush=True)
    return report(rows)


def report(rows):
    (ROOT / "corpus" / "explog_expr_results.json").write_text(json.dumps(rows, indent=1) + "\n")
    t3 = [r for r in rows if any(i.startswith("T3") for i in r["issues"])]
    rule14 = [r for r in rows if any(i.startswith("recorded") for i in r["issues"])]
    slow = [r for r in rows if r.get("t2b")]
    counts = {}
    for r in rows:
        k = (r["group"], r["res"]["outcome"] + (" " + r["res"]["kind"] if "kind" in r["res"] else "")
             if "res" in r else "skipped")
        counts[k] = counts.get(k, 0) + 1
    L = ["# Exp/log corpus from expressions (ADR 0008 S6)", "",
         "Generated by `scripts/run_expr_corpus.py`: every corpus entry with an expression, run",
         "through `integrateExpr` (parser sugar, builder, checker, `risch` on the computed tower).",
         "Full record: `corpus/explog_expr_results.json`.", "", "## Outcomes", "",
         "| group | outcome | entries |", "|---|---|---|"]
    for (g, o), n in sorted(counts.items()):
        L.append(f"| {g} | {o} | {n} |")
    L += ["", "## T3 rows (ADR 0008: stop and report)", ""]
    L += [f"- {r['id']}: {'; '.join(r['issues'])}" for r in t3] or ["None."]
    L += ["", "## Recorded rule-14 changes", ""]
    L += [f"- {r['id']}: {'; '.join(r['issues'])}" for r in rule14] or ["None."]
    L += ["", "## T2b (builder over 60 s, or over 10× the checker with at least 1 s)", "",
          "| id | group | outcome | build ms | check ms |", "|---|---|---|---|---|"]
    L += [f"| {r['id']} | {r['group']} | {r['res']['outcome']} {r['res'].get('kind', '')} | "
          f"{r['res'].get('build_ms')} | {r['res'].get('check_ms')} |" for r in slow]
    (ROOT / "corpus" / "EXPLOG_EXPR.md").write_text("\n".join(L) + "\n")
    print(f"outcomes: {counts}")
    print(f"T3 rows: {[r['id'] for r in t3]}")
    print(f"recorded rule 14: {[r['id'] for r in rule14]}")
    print(f"T2b: {[r['id'] for r in slow]}")
    return 1 if t3 else 0


if __name__ == "__main__":
    mp.set_start_method("fork")
    sys.exit(main())
