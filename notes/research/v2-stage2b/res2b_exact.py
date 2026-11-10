"""Exact residue fields for the 202 entries (untrusted triage).
# Usage: ~/venvs/risch/bin/python -I notes/research/v2-stage2b/<this>.py TRIAGE_JSON
# (TRIAGE_JSON: the --json output of notes/research/adr11-rubi-alg-triage.py). Untrusted triage.
At a place over a root a of q (irreducible, q !| P): res = s(a)/sqrt(P(a)), s(a) in Q(a).
At infinity (deg P even): res = ±resInfQ/sqrt(lc)."""
import json, sys
from collections import Counter
import sympy as sp
sys.path.insert(0, "scripts")
import hyp_frontend as H
x, a, t = sp.symbols("x a t")
rows = [r for r in json.load(open(sys.argv[1])) if r["kind"] == "residues"]
def fin_residue(C, P, q):
    """s(a) mod q(a), as an expression in a, for the place over a root a of q."""
    num, den = sp.fraction(sp.cancel(C))
    m = sp.Poly(den, x).count_roots() if False else None
    # pole order of C at a root of q
    k = 0; d = sp.Poly(den, x); qq = sp.Poly(q, x)
    while d.rem(qq).is_zero: d = d.quo(qq); k += 1
    if k == 0: return sp.Integer(0)
    rest = sp.cancel(num / d.as_expr())          # C = rest / q^k
    qt = sp.expand(q.subs(x, a + t)) - q.subs(x, a)   # q(a + t) with q(a) = 0
    expr = rest.subs(x, a + t) / qt ** k * (P.subs(x, a + t) / P.subs(x, a)) ** sp.Rational(-1, 2)
    ser = sp.series(expr, t, 0, 1).removeO()
    s = sp.cancel(ser.coeff(t, -1))
    # reduce modulo q(a)
    n_, d_ = sp.fraction(s)
    qa = sp.Poly(q.subs(x, a), a)
    n_ = sp.Poly(n_, a).rem(qa); d_ = sp.Poly(d_, a).rem(qa)
    inv = sp.invert(d_.as_expr(), qa.as_expr(), a)
    return sp.Poly(sp.expand(n_.as_expr() * inv), a).rem(qa).as_expr()
out = []; cnt = Counter()
for r in rows:
    P = sp.sympify(r["P"]); C = sp.sympify(r["C"]); dP = r["d"]
    Cd = sp.fraction(sp.cancel(C))[1]
    parts = []
    for q, _ in sp.factor_list(Cd)[1]:
        if sp.degree(q, x) == 0 or sp.rem(P, q, x) == 0: continue
        try:
            s = fin_residue(C, P, q)
        except Exception as ex:
            parts.append(("finite", int(sp.degree(q, x)), "error " + type(ex).__name__)); continue
        if s == 0: continue
        dq = int(sp.degree(q, x))
        if dq == 1:
            al = sp.solve(q, x)[0]; Pa = P.subs(x, al); sv = sp.nsimplify(s.subs(a, al))
            r_ = sp.sqrt(Pa)
            kind = "Q" if r_.is_rational else ("Q(i)" if (-Pa) > 0 and sp.sqrt(-Pa).is_rational else f"Q(sqrt({sp.sqrt(Pa).radsimp()}))")
            parts.append(("finite", 1, "rational" if kind == "Q" else "quadratic"))
        else:
            parts.append(("finite", dq, "degree >= 2 field"))
    if dP % 2 == 0:
        try:
            # cr after reduction is not available here: use the triage's numeric 'max_res' only to know nonzero;
            lc = sp.Poly(P, x).LC()
            parts.append(("infinity", 0, "rational" if sp.sqrt(lc).is_rational else "quadratic"))
        except Exception:
            parts.append(("infinity", 0, "error"))
    out.append(dict(file=r["file"], line=r["line"], f=r["f"], rubi=r["rubi"], genus=r["genus"], parts=parts))
json.dump(out, open("res2b_exact.json", "w"), indent=1)
