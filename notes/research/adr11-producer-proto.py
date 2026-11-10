"""Prototype of ADR 0011's untrusted producer, run over the triage's genus >= 1 entries.

Usage: ~/venvs/risch/bin/python -I notes/research/adr11-producer-proto.py TRIAGE_JSON [--selftest]

For the odd part c/y (c = B·P, from adr11-rubi-alg-triage.py's json), mirroring Draft.lean's
checks in sympy (exact arithmetic):
1. Hermite part h = n/E (E: each factor q^k of den(c) gives q^(k-1), or q^k when q | P), with n
   solved so that c_r = c - (2P h' + P' h)/2 is a polynomial; none -> "hermite: no h" (a nonzero
   residue at a finite place).
2. deg P even: the residue at infinity resInfQ(P, c_r) (the Lean formula); nonzero -> refusal.
3. the system 2P b' + P' b = 2 c_r, deg b <= deg c_r + 1 - deg P: a solution b (integral) or an
   inconsistency vector (notElementary).
Prints the counts against Rubi's answer. A prototype for the corpus estimate, not S3's producer.
"""

import json
import sys
from collections import Counter

import sympy as sp

x = sp.Symbol("x")


def hermite(c, P):
    num, den = sp.fraction(sp.cancel(c))
    E = sp.Integer(1)
    for q, k in sp.factor_list(den)[1]:
        E *= q ** (k if sp.rem(P, q, x) == 0 else k - 1)
    E = sp.expand(E)
    if sp.degree(E, x) <= 0:
        return sp.Integer(0)
    deg_n = int(max(sp.degree(num, x), 0) + sp.degree(den, x) + sp.degree(P, x) + 2)
    cs = sp.symbols(f"n0:{deg_n + 1}")
    n = sum(ci * x ** i for i, ci in enumerate(cs))
    h = n / E
    cr = sp.together(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)
    N, D = sp.fraction(cr)
    r = sp.Poly(sp.rem(sp.expand(N), sp.expand(D), x), x)
    sol = sp.solve(r.coeffs(), cs, dict=True)
    if not sol:
        return None
    s = {ci: sol[0].get(ci, 0) for ci in cs}
    return sp.cancel(h.subs(s).subs({ci: 0 for ci in cs}))  # free parameters set to 0


def res_inf_q(P, cr):
    d = int(sp.degree(P, x))
    m = d // 2
    Pp = sp.Poly(P, x)
    lc = Pp.LC()
    u = sp.Symbol("u")
    nmax = int(sp.degree(cr, x)) + 3 if cr != 0 else 3
    e = sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u) / lc - 1))
    tau = sp.series((1 + e) ** sp.Rational(-1, 2), u, 0, nmax).removeO()
    cp = sp.Poly(cr, x) if cr != 0 else sp.Poly(0, x)
    tot = 0
    for i in range(cp.degree() + 1 if cr != 0 else 0):
        if m <= i + 1:
            tot += cp.coeff_monomial(x ** i) * tau.coeff(u, i + 1 - m)
    return sp.nsimplify(tot)


def lin(P, cr):
    d = int(sp.degree(P, x))
    if cr == 0:
        return "sol", 0
    N = int(sp.degree(cr, x)) + 1 - d
    rhs = sp.Poly(2 * cr, x)
    if N < 0:
        return "incons", None
    bs = sp.symbols(f"b0:{N + 1}")
    b = sum(bi * x ** i for i, bi in enumerate(bs))
    eq = sp.Poly(sp.expand(2 * P * sp.diff(b, x) + sp.diff(P, x) * b - 2 * cr), x)
    sol = sp.solve(eq.coeffs(), bs, dict=True)
    return ("sol", sol[0]) if sol else ("incons", None)


def decide(P, c):
    h = hermite(c, P)
    if h is None:
        return "refused: hermite (finite residue)"
    cr = sp.cancel(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)
    if sp.fraction(cr)[1].free_symbols:
        return "refused: hermite (finite residue)"
    if int(sp.degree(P, x)) % 2 == 0 and res_inf_q(P, cr) != 0:
        return "refused: residue at infinity"
    return {"sol": "integral", "incons": "notElementary"}[lin(P, cr)[0]]


def selftest():
    P3, P4 = x ** 3 + 1, x ** 4 + 1
    cases = [(P3, sp.Integer(1), "notElementary"), (P3, x ** 2, "integral"),
             (P4, x ** 2, "notElementary"), (P4, x, "refused: residue at infinity"),
             (P3, 1 / x ** 2, "notElementary"), (P3, 1 / x, "refused: hermite (finite residue)"),
             (P3, sp.Rational(3, 2) * x - P3 / x ** 2, "integral"),
             # a Hermite system with free parameters (x/(1-x^4)^(3/2) = (x^2/(2y))'): integral
             (1 - x ** 4, -x / (x ** 4 - 1), "integral")]
    bad = 0
    for P, c, want in cases:
        got = decide(P, c)
        bad += got != want
        print(("ok   " if got == want else "FAIL ") + f"P={P}, c={c}: {got} (want {want})")
    print(f"{bad} failure(s)")
    return bad


def main(argv):
    if "--selftest" in argv:
        return 1 if selftest() else 0
    rows = json.load(open(argv[1]))
    cnt = Counter()
    odd = []
    for r in rows:
        if r["kind"] not in ("residue-free", "residues"):
            continue
        P = sp.sympify(r["P"], locals={"x": x})
        c = sp.sympify(r["C"], locals={"x": x})
        try:
            got = decide(P, c)
        except Exception as ex:  # noqa: BLE001
            got = f"error: {type(ex).__name__}"
        cnt[(r["kind"], r["rubi"], got)] += 1
        if (r["rubi"] == "elementary") != (got == "integral") and not got.startswith("refused"):
            odd.append((r["file"], r["line"], r["f"], r["rubi"], got))
    for k, n in sorted(cnt.items()):
        print(f"  {n:4d}  triage {k[0]:13s} Rubi {k[1]:10s} -> {k[2]}")
    print(f"answer differs from Rubi's: {len(odd)}")
    for o in odd[:20]:
        print("   ", o)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
