"""Run the exp/log smoke corpus and cross-check it with SymPy (Phase 3 exit, item 1).

Usage (after `lake build expcorpus` and scripts/make_expcorpus.py):
    ~/venvs/risch/bin/python -I scripts/run_expcorpus.py [--secs S] [--only ID,...]

For each entry of corpus/explog.json:
  * ours: the compiled runner `.lake/build/bin/expcorpus corpus/explog.json ID` (`risch`,
    Scripts/ExpCorpus.lean) under scripts/proclimit.py (`--secs`, default 120 s; 4 GB
    resident). A run killed at the limit is recorded with outcome `timeout`.
  * an independent check of our `integral` answers (when they use no RootSum): v + sum
    c log u, with each t_k replaced by its exp/log, is differentiated by SymPy and compared
    numerically with the integrand (the runner's certificate is already checked in Lean by
    `checkTowerIntegral`; this re-checks the corpus plumbing: parsing, tower, printing).
  * SymPy: risch_integrate(f, x) in a child process (60 s, 3 GB): `notElementary` if the
    answer contains a NonElementaryIntegral, `integral` otherwise (its derivative is checked
    numerically), `unsupported` on NotImplementedError, `timeout`/`error` otherwise.
Results: corpus/explog_results.json, corpus/explog_results.csv, and the triage table
corpus/EXPLOG_TRIAGE.md, with one row per entry that has an issue: ours differs from the
expected answer or from a decided SymPy answer, ours is not a definite answer
(unknown, timeout, internalError, notYetImplemented, invalidTower), or a check failed.
Every `unknown` row lists its cited questions. The exit criterion is printed at the end:
no wrong definite answer, no internalError, every unknown logged with its questions.
"""

import argparse
import csv
import json
import multiprocessing as mp
import resource
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402

from sympy import Integer, Rational, Symbol, diff, exp, log, sympify  # noqa: E402
from sympy.integrals.risch import NonElementaryIntegral, risch_integrate  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "corpus" / "explog.json"
EXE = ROOT / ".lake" / "build" / "bin" / "expcorpus"
x = Symbol("x")
RSS_MB = 4096
SYMPY_SECS = 60
SYMPY_MEM = 3 * 1024**3
PTS = (Rational(37, 100), Rational(13, 10), Rational(271, 100))

# Hand triage, by id (filled in after reading each row; see the module docstring).
TRIAGE = json.loads((ROOT / "corpus" / "explog_triage_notes.json").read_text()) \
    if (ROOT / "corpus" / "explog_triage_notes.json").exists() else {}


def tree_expr(j, gens):
    if isinstance(j, str):
        if j == "x":
            return x
        if j.startswith("t"):
            return gens[int(j[1:]) - 1]
        return Rational(j)
    op, args = j[0], j[1:]
    if op == "+":
        return sum((tree_expr(a, gens) for a in args), Integer(0))
    if op == "*":
        r = Integer(1)
        for a in args:
            r *= tree_expr(a, gens)
        return r
    if op == "-":
        return tree_expr(args[0], gens) - tree_expr(args[1], gens)
    if op == "neg":
        return -tree_expr(args[0], gens)
    if op == "/":
        return tree_expr(args[0], gens) / tree_expr(args[1], gens)
    if op == "^":
        return tree_expr(args[0], gens) ** int(args[1])
    raise ValueError(op)


def tower_gens(tower):
    gens = []
    for kind, e in tower:
        a = tree_expr(e, gens)
        gens.append(exp(a) if kind == "exp" else log(a))
    return gens


def lvl_expr(s, gens):
    """Parse the runner's printed element (Scripts/ExpCorpus.lean showLvl)."""
    loc = {"x": x}
    for k, g in enumerate(gens):
        loc[f"t{k + 1}"] = g
    return sympify(s.replace("^", "**"), locals=loc)


def close(a, b):
    """a = b numerically at every point of PTS, with a **relative** tolerance: towers such as
    e^{e^{e^x}} reach about 10^(10^6) at x = 2.71, where an absolute tolerance fails honest
    answers (R-exp-1198 in the first run, 2026-11-05)."""
    for p in PTS:
        va, vb = a.subs(x, p).evalf(60), b.subs(x, p).evalf(60)
        d = abs(va - vb)
        if not (d.is_finite and vb.is_finite) or d > Rational(1, 10**20) * (1 + abs(vb)):
            return False  # NaN or infinity fails (the first run accepted a 0/0: R-log-299)
    return True


def check_ours(entry, res):
    gens = tower_gens(entry["tower"])
    f = tree_expr(entry["f"], gens)
    F = lvl_expr(res["v"], gens)
    for c, u in res["logs"]:
        F += Rational(c) * log(lvl_expr(u, gens))
    return close(diff(F, x), f)


def sympy_job(fs):
    f = sympify(fs, locals={"x": x})
    try:
        r = risch_integrate(f, x)
    except NotImplementedError as err:
        return {"class": "unsupported", "detail": str(err)[:200]}
    if r.has(NonElementaryIntegral):
        return {"class": "notElementary", "answer": str(r)[:400]}
    ok = close(diff(r, x), f)
    return {"class": "integral" if ok else "integral?", "answer": str(r)[:400], "checked": ok}


def _child(fn, args, q):
    resource.setrlimit(resource.RLIMIT_AS, (SYMPY_MEM, SYMPY_MEM))
    try:
        q.put(("ok", fn(*args)))
    except Exception as err:  # noqa: BLE001
        q.put(("error", f"{type(err).__name__}: {str(err)[:200]}"))


def limited(fn, *args, secs):
    q = mp.Queue()
    p = mp.Process(target=_child, args=(fn, args, q))
    p.start()
    p.join(secs)
    if p.is_alive():
        p.kill()
        p.join()
        return {"class": "timeout"}
    if q.empty():
        return {"class": "error", "detail": "child died (memory limit?)"}
    st, r = q.get()
    return r if st == "ok" else {"class": "error", "detail": r}


def run_ours(eid, secs):
    st, t, rss, rc, out, err = proclimit.run_limited(
        [str(EXE), str(CORPUS), eid], secs, RSS_MB, cwd=ROOT)
    base = {"secs": round(t, 2), "rss_mb": round(rss)}
    if st != "ok":
        return {"outcome": st, **base}
    if rc != 0:
        return {"outcome": "runnerError", "detail": err.strip()[:300], **base}
    return {**json.loads(out.strip().splitlines()[-1]), **base}


def issues(e, ours, sym):
    out = []
    o, ex = ours["outcome"], e["expected"]
    definite = o in ("integral", "notElementary")
    if definite and o != ex:
        if e["strength"] == "presumed" and o == "integral":
            out.append(f"ours integral, Rubi's answer presumed notElementary")
        else:
            out.append(f"WRONG: ours {o}, expected {ex} ({e['strength']})")
    if o == "integral" and ours.get("check") is False:
        out.append("WRONG: our antiderivative fails the independent check")
    if not definite:
        out.append(f"ours {o}")
    elif ours.get("first_limit"):
        out.append(f"slow: {ours['first_limit']}, answered in the slow-case pass")
    sc = sym["class"]
    if sc in ("integral", "notElementary") and definite and sc != o:
        out.append(f"SymPy {sc}")
    if sc not in ("integral", "notElementary"):
        out.append(f"SymPy {sc}")
    return out


def selftest(corpus):
    """Negative controls (CLAUDE.md rules 9, 9b): the independent check and the issue
    classifier must reject forged answers; honest answers must pass."""
    by = {e["id"]: e for e in corpus}
    fails = []

    def expect(name, got, want):
        if got != want:
            fails.append(f"{name}: got {got}, want {want}")

    e = by["X-expx-1x"]
    ours = run_ours(e["id"], 60)
    expect("honest X-expx-1x", check_ours(e, ours), True)
    expect("v + x", check_ours(e, {**ours, "v": f"({ours['v']}) + x"}), False)
    expect("v = 0, no logs (degenerate)", check_ours(e, {**ours, "v": "0", "logs": []}), False)
    expect("2 v", check_ours(e, {**ours, "v": f"2*({ours['v']})"}), False)
    e = by["S-prim-log"]
    ours = run_ours(e["id"], 60)
    expect("honest S-prim-log", check_ours(e, ours), True)
    # the right v read in another entry's tower (t1 = exp x instead of log x)
    expect("wrong tower", check_ours(by["S-hexp-x"], ours), False)
    e = by["H-repeated-pole"]
    ours = run_ours(e["id"], 60)
    expect("honest H-repeated-pole", check_ours(e, ours), True)
    if ours["logs"]:
        c, u = ours["logs"][0]
        expect("log coefficient doubled",
               check_ours(e, {**ours, "logs": [[str(2 * Rational(c)), u]] + ours["logs"][1:]}), False)
        expect("log term dropped", check_ours(e, {**ours, "logs": ours["logs"][1:]}), False)
    else:
        fails.append("H-repeated-pole: expected a log term to forge")
    sym_int, sym_ne = {"class": "integral"}, {"class": "notElementary"}
    ent = {"expected": "integral", "strength": "source"}
    expect("ours notElementary vs expected integral",
           any(i.startswith("WRONG") for i in issues(ent, {"outcome": "notElementary"}, sym_int)),
           True)
    ent = {"expected": "notElementary", "strength": "source"}
    expect("ours integral vs expected notElementary",
           any(i.startswith("WRONG") for i in issues(ent, {"outcome": "integral"}, sym_ne)), True)
    expect("failed independent check",
           any(i.startswith("WRONG") for i in
               issues({"expected": "integral", "strength": "verified"},
                      {"outcome": "integral", "check": False}, sym_int)), True)
    expect("honest agreement has no issue",
           issues({"expected": "integral", "strength": "verified"},
                  {"outcome": "integral", "check": True}, sym_int), [])
    expect("internalError is an issue",
           issues({"expected": "integral", "strength": "verified"},
                  {"outcome": "internalError"}, sym_int) != [], True)
    expect("SymPy disagreement is an issue",
           issues({"expected": "integral", "strength": "verified"},
                  {"outcome": "integral", "check": True}, sym_ne) != [], True)
    expect("a slow answer (first limit hit) is an issue",
           issues({"expected": "integral", "strength": "verified"},
                  {"outcome": "integral", "check": True, "first_limit": "timeout at 120 s"},
                  sym_int) != [], True)
    for f in fails:
        print("SELFTEST FAIL", f)
    print(f"selftest: {15 - len(fails)} of 15 controls behave as expected")
    return not fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", type=float, default=120)
    ap.add_argument("--only", default="")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--retriage", action="store_true",
                    help="recompute issues and triage from the existing results (no runs)")
    ap.add_argument("--retry-timeouts", type=float, default=0, metavar="S",
                    help="re-run, with limit S, the entries of the existing results that timed "
                         "out, and merge (the slow-case pass; the first limit is kept in "
                         "`first_limit`)")
    ap.add_argument("--no-lock", action="store_true",
                    help="correctness mode: do not take the gate lock; times are not measurements")
    a = ap.parse_args()
    # wait for a running gate, unless --no-lock (CLAUDE.md rule 12)
    proclimit.gate_lock("run_expcorpus", take=not a.no_lock)
    corpus = json.loads(CORPUS.read_text())
    if not selftest(corpus):
        return 2
    if a.selftest:
        return 0
    if a.retriage:
        by = {e["id"]: e for e in corpus}
        rows = json.loads((ROOT / "corpus" / "explog_results.json").read_text())
        for r in rows:
            r["tower"] = by[r["id"]]["tower_desc"]
            r["issues"] = issues(by[r["id"]], r["ours"], r["sympy"])
            r["triage"] = TRIAGE.get(r["id"], "" if not r["issues"] else "UNTRIAGED")
        return report(rows)
    prev = {}
    if a.retry_timeouts:
        prev = {r["id"]: r for r in
                json.loads((ROOT / "corpus" / "explog_results.json").read_text())}
        keep = {i for i, r in prev.items() if r["ours"]["outcome"] == "timeout"}
        a.secs = a.retry_timeouts
    elif a.only:
        # run these entries and merge them into the existing results (others are kept)
        keep = set(a.only.split(","))
        res = ROOT / "corpus" / "explog_results.json"
        if res.exists():
            prev = {r["id"]: r for r in json.loads(res.read_text())}
    else:
        keep = None
    rows = []
    for e in corpus:
        if keep is not None and e["id"] not in keep:
            if e["id"] in prev:
                rows.append({**prev[e["id"]], "tower": e["tower_desc"]})
            continue
        ours = run_ours(e["id"], a.secs)
        if a.retry_timeouts and e["id"] in prev:
            ours["first_limit"] = f"timeout at {prev[e['id']]['ours']['secs']} s"
        if ours["outcome"] == "integral" and ours.get("roots", 0) == 0:
            r = limited(check_ours, e, ours, secs=SYMPY_SECS)
            ours["check"] = r if isinstance(r, bool) else None
            if not isinstance(r, bool):
                ours["check_detail"] = r
        sym = limited(sympy_job, e["f_exact"], secs=SYMPY_SECS)
        iss = issues(e, ours, sym)
        rows.append({"id": e["id"], "source": e["source"], "expected": e["expected"],
                     "strength": e["strength"], "tower": e["tower_desc"], "f": e["f_exact"],
                     "ours": ours, "sympy": sym, "issues": iss,
                     "triage": TRIAGE.get(e["id"], "" if not iss else "UNTRIAGED")})
        print(e["id"], ours["outcome"], ours["secs"], sym["class"], "; ".join(iss),
              file=sys.stderr, flush=True)
    return report(rows)


def report(rows):
    (ROOT / "corpus" / "explog_results.json").write_text(json.dumps(rows, indent=1) + "\n")
    with open(ROOT / "corpus" / "explog_results.csv", "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["id", "expected", "strength", "ours", "secs", "rss_mb", "check", "sympy",
                    "issues"])
        for r in rows:
            w.writerow([r["id"], r["expected"], r["strength"], r["ours"]["outcome"],
                        r["ours"]["secs"], r["ours"]["rss_mb"], r["ours"].get("check", ""),
                        r["sympy"]["class"], "; ".join(r["issues"])])
    write_triage(rows)
    wrong = [r["id"] for r in rows if any(i.startswith("WRONG") for i in r["issues"])]
    internal = [r["id"] for r in rows if r["ours"]["outcome"] in ("internalError", "runnerError")]
    unk_noq = [r["id"] for r in rows
               if r["ours"]["outcome"] == "unknown" and not r["ours"].get("questions")]
    untriaged = [r["id"] for r in rows if r["triage"] == "UNTRIAGED"]
    counts = {}
    for r in rows:
        counts[r["ours"]["outcome"]] = counts.get(r["ours"]["outcome"], 0) + 1
    print(f"outcomes: {counts}")
    print(f"wrong definite answers: {wrong}")
    print(f"internalError: {internal}")
    print(f"unknown without cited questions: {unk_noq}")
    print(f"untriaged rows: {untriaged}")
    ok = not wrong and not internal and not unk_noq
    print("CRITERION", "MET" if ok else "NOT MET")
    return 0 if ok else 1


def write_triage(rows):
    L = ["# Exp/log smoke corpus: triage (Phase 3 exit, item 1)", "",
         "Generated by `scripts/run_expcorpus.py` from `corpus/explog.json` (built by",
         "`scripts/make_expcorpus.py`; excluded inputs and why: `corpus/explog_excluded.json`).",
         "One row per entry with an issue; every other entry gave the expected definite answer,",
         "our `integral` answers passed the independent check, and SymPy agreed. Full record:",
         "`corpus/explog_results.json`. Triage notes: `corpus/explog_triage_notes.json`.", "",
         "| id | expected | ours | SymPy | issue | cited questions | triage |",
         "|---|---|---|---|---|---|---|"]
    for r in rows:
        if not r["issues"]:
            continue
        o = r["ours"]
        qs = "; ".join(f"j={q['j']} {q['site']} b={q['bound']} α={q['alpha']}"
                       for q in o.get("questions", []))
        L.append(f"| {r['id']} | {r['expected']} ({r['strength']}) | {o['outcome']} "
                 f"({o['secs']} s) | {r['sympy']['class']} | {'; '.join(r['issues'])} | "
                 f"{qs} | {r['triage']} |")
    (ROOT / "corpus" / "EXPLOG_TRIAGE.md").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    mp.set_start_method("fork")
    sys.exit(main())
