"""SymPy cross-check of the task-11 corpus results.

Usage (after scripts/run_corpus.py):
    ~/venvs/risch/bin/python scripts/sympy_crosscheck.py

For each integrand f = num/den of corpus/rational.json, with our outcome from
corpus/results.json:
  * SymPy's ratint(f, x) is computed, and its derivative is compared with f
    (SymPy can be wrong too).
  * The SymPy answer is classified: "rational residues" if it contains no
    atan, RootSum, I or irrational number; "irrational residues" otherwise.
    It must agree with our outcome (integral / needsAlgebraicExtension) and
    with the class the source implies, where it implies one.
  * integral: our v + sum c log G is differentiated by SymPy and compared
    with f (independent of our checker).
  * needsAlgebraicExtension: our p must have no rational root, and must divide
    R = res_x(D, A - t D') computed by SymPy from its own Hermite reduction.
The whole check of one integrand (ratint, simplify, resultant) runs in a child
process that is killed after 30 s and is capped at 3 GB of address space;
partial results reached before the limit are kept. Every failed check,
disagreement or timeout becomes a row of the triage
table, corpus/TRIAGE.md; the full record is corpus/sympy_crosscheck.json.
"""

import json
import multiprocessing as mp
import resource
from pathlib import Path

from sympy import (I, Poly, Pow, Rational, RootSum, atan, cancel, diff, log, resultant,
                   simplify, symbols, sympify)
from sympy.integrals.rationaltools import ratint, ratint_ratpart

ROOT = Path(__file__).resolve().parent.parent
x, t = symbols("x t")
CHECK_SECS = 30
CHECK_MEM_BYTES = 3 * 1024**3


# Hand triage of the issues seen in the task-11 run (2026-10-29), by id.
TRIAGE = {
    "G-11.13": "SymPy limitation, not ours. ratint returns nested radicals and atan; "
               "simplifying its derivative exceeds 30 s. Checked by hand without "
               "simplify: SymPy's answer is irrational (atan, sqrt); our p = "
               "c*(t^3 - t^2 + t + 1)^2 has no rational root and equals "
               "R = res_x(D, A - tD').",
    "H-big2": "Known limit (module docs of Risch/Rational/Integrate.lean): a deliberate "
              "stress case with roots near 10^9 and residue denominators "
              "of 3.5e15 to 4.0e18; rational-root search by trial division "
              "exceeds 60 s. Not a realistic integrand, so "
              "conditional task 8b is not triggered. SymPy: integral, as expected.",
}


def poly_expr(cs):
    return sum(Rational(c) * x**i for i, c in enumerate(cs))


def irrational(expr):
    if expr.has(atan) or expr.has(RootSum) or expr.has(I):
        return True
    return any(p.base.is_Number and not p.exp.is_Integer for p in expr.atoms(Pow))


def log_part_resultant(num, den):
    """R(t) = res_x(D, A - t D') for the logarithmic part of num/den."""
    n, d = Poly(poly_expr(num), x), Poly(poly_expr(den), x)
    g = n.gcd(d)
    n, d = n.quo(g), d.quo(g)
    _, r = n.div(d)
    _, h = ratint_ratpart(r, d, x)
    a, dd = (Poly(e, x) for e in cancel(h).as_numer_denom())
    if dd.degree() == 0:
        return None
    return Poly(resultant(dd.as_expr(), (a - t * dd.diff(x)).as_expr(), x), t)


def check(entry, ours, q):
    """Run every check; put the row on q after each stage (partial results)."""
    f = poly_expr(entry["num"]) / poly_expr(entry["den"])
    row = {"id": entry["id"], "expected": entry["expected"], "ours": ours["outcome"],
           "issues": [], "sympy_class": None, "stage": "ratint"}
    q.put(dict(row))
    try:
        sval = str(ratint(f, x))
        row["sympy_status"] = "ok"
    except Exception as exc:  # noqa: BLE001 - report SymPy failures as data
        row["sympy_status"] = "error"
        row["issues"].append(f"SymPy error: {exc!r}")
        sval = None
    sclass = None
    if sval is not None:
        ans = sympify(sval)
        row["sympy"] = sval
        row["stage"] = "simplify SymPy answer"
        q.put(dict(row))
        if simplify(diff(ans, x) - f) != 0:
            row["issues"].append("SymPy's answer does not differentiate to f")
        sclass = "needsAlgebraicExtension" if irrational(ans) else "integral"
    row["sympy_class"] = sclass
    row["stage"] = "check our answer"
    q.put(dict(row))

    if ours["outcome"] not in ("integral", "needsAlgebraicExtension"):
        row["issues"].append(f"our run: {ours['outcome']}")
    else:
        if sclass is not None and sclass != ours["outcome"]:
            row["issues"].append(f"class: ours {ours['outcome']}, SymPy {sclass}")
        if entry["expected"] is not None and entry["expected"] != ours["outcome"]:
            row["issues"].append(f"class: ours {ours['outcome']}, source {entry['expected']}")
        res = ours["result"]
        if ours["outcome"] == "integral":
            ours_expr = poly_expr(res["vnum"]) / poly_expr(res["vden"]) + sum(
                (Rational(l["c"]) * log(poly_expr(l["G"])) for l in res["logs"]), 0)
            row["ours_expr"] = str(ours_expr)
            if simplify(diff(ours_expr, x) - f) != 0:
                row["issues"].append("our answer does not differentiate to f (SymPy)")
            if ours.get("kernel_status") != "ok":
                row["issues"].append(f"kernel check: {ours.get('kernel_status')}")
        else:
            p = Poly(poly_expr(res["p"]).subs(x, t), t)
            row["ours_p"] = str(p.as_expr())
            if any(fac.degree() == 1 for fac, _ in p.factor_list()[1]):
                row["issues"].append("our p has a rational root")
            r = log_part_resultant(entry["num"], entry["den"])
            if r is None or not r.rem(p).is_zero:
                row["issues"].append("our p does not divide SymPy's res_x(D, A - t D')")
    row["stage"] = "done"
    q.put(dict(row))


def _child(entry, ours, q):
    resource.setrlimit(resource.RLIMIT_AS, (CHECK_MEM_BYTES, CHECK_MEM_BYTES))
    try:
        check(entry, ours, q)
    except MemoryError:
        pass  # the parent reports the last stage reached


def check_limited(entry, ours):
    """check() in a child process, killed after CHECK_SECS seconds."""
    q = mp.Queue()
    p = mp.Process(target=_child, args=(entry, ours, q))
    p.start()
    p.join(CHECK_SECS)
    killed = p.is_alive()
    if killed:
        p.kill()
        p.join()
    row = None
    while True:
        try:
            row = q.get(timeout=0.5)
        except Exception:  # noqa: BLE001 - queue.Empty
            break
    if row is None:
        row = {"id": entry["id"], "expected": entry["expected"], "ours": ours["outcome"],
               "issues": [], "sympy_class": None, "stage": "start"}
    if row["stage"] != "done":
        why = f"timeout ({CHECK_SECS} s)" if killed else f"child died (exit {p.exitcode})"
        row["issues"].append(f"SymPy check {why} during: {row['stage']}")
    return row


def main():
    corpus = {e["id"]: e for e in json.loads((ROOT / "corpus" / "rational.json").read_text())}
    results = json.loads((ROOT / "corpus" / "results.json").read_text())["results"]
    rows = []
    for r in results:
        row = check_limited(corpus[r["id"]], r)
        rows.append(row)
        print(row["id"], row["ours"], row["sympy_class"], "; ".join(row["issues"]) or "ok",
              flush=True)
    (ROOT / "corpus" / "sympy_crosscheck.json").write_text(json.dumps(rows, indent=1) + "\n")
    lines = ["# SymPy cross-check triage (task 11)", "",
             "Generated by `scripts/sympy_crosscheck.py` (SymPy 1.14.0). One row per",
             "integrand with an issue; integrands not listed passed every check.", "",
             "| id | expected | ours | SymPy class | issue | triage |", "|---|---|---|---|---|---|"]
    for row in rows:
        for issue in row["issues"]:
            lines.append(f"| {row['id']} | {row['expected']} | {row['ours']} | "
                         f"{row['sympy_class']} | {issue} | {TRIAGE.get(row['id'], '*to triage*')} |")
    if not any(row["issues"] for row in rows):
        lines.append("| — | | | | no issues | |")
    (ROOT / "corpus" / "TRIAGE.md").write_text("\n".join(lines) + "\n")
    print(f"{sum(1 for r in rows if r['issues'])} integrands with issues")


if __name__ == "__main__":
    main()
