"""Self-test of scripts/hyp_frontend.py (ADR 0011 S4), with negative controls (CLAUDE.md rule 9).

Usage: ~/venvs/risch/bin/python -I scripts/test_hyp_frontend.py

Honest inputs translate and get the expected witness kind; the front end refuses what is out of
stage 2a's input class; a deliberately wrong translation is refused by rule 3; the producer's
witnesses satisfy what Lean checks (re-checked here in SymPy, independently of the producer's
own solve).
"""

import sys
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hyp_frontend as H  # noqa: E402

x = H.x
fails = 0


def check(name, cond):
    global fails
    print(("ok   " if cond else "FAIL ") + name)
    fails += not cond


def witness_ok(pr, c, cr):
    """Lean's checkCurve, isPoly c_r and checkLin, in SymPy."""
    P = pr.P
    ok = sp.expand(c.s * P + c.t * sp.diff(P, x) - 1) == 0
    ok &= not sp.fraction(sp.cancel(cr))[1].free_symbols
    ok &= sp.cancel(cr - H.cr_of(pr.B, P, c.h)) == 0
    kind, w = c.lin
    if kind == "sol":
        ok &= sp.expand(2 * P * sp.diff(w, x) + sp.diff(P, x) * w - 2 * cr) == 0
    else:
        d = sp.degree(P, x)
        N = (sp.degree(cr, x) if cr != 0 else 0) + 1 - d
        ev = lambda g: sum(sp.Rational(q.numerator, q.denominator) *  # noqa: E731
                           sp.Poly(g, x).coeff_monomial(x ** i) for i, q in enumerate(w))
        for j in range(max(N + 1, 0)):
            ok &= ev(sp.expand(2 * P * sp.diff(x ** j, x) + sp.diff(P, x) * x ** j)) == 0
        ok &= ev(sp.expand(2 * cr)) != 0
    return bool(ok)


honest = [("1/sqrt(x**3+1)", "notElementary"), ("x**2/sqrt(x**3+1)", "integral"),
          ("x**2/sqrt(x**4+1)", "notElementary"), ("1/(x**2*sqrt(x**3+1))", "notElementary"),
          ("x + 1/sqrt(x**3+1)", "notElementary"), ("3*x/(2*sqrt(x**3+1)) - sqrt(x**3+1)/x**2",
                                                   "integral"),
          ("1/sqrt(4*x**3+4)", "notElementary"), ("1/sqrt(x**5+1)", "notElementary"),
          ("x/sqrt(x**4+1)", "refused Risch.Hyp.HypRefuse.residueAtInfinity")]
for txt, want in honest:
    try:
        pr = H.translate(H.g0.parse(txt))
        c, cr = H.produce(pr)
        got = H.expected(pr, c, cr)
        check(f"honest {txt}: {got}", got == want and witness_ok(pr, c, cr))
    except H.Refuse as ex:
        check(f"honest {txt}: refused ({ex})", False)

refused = ["1/sqrt(x**2+1)", "1/(sqrt(x**3+1)*sqrt(x**3+2))", "1/sqrt(x**3*(x+1))",
           "1/sqrt((x**3+1)/x)", "(x**3+1)**(1/3)", "exp(x)/sqrt(x**3+1)", "sqrt(x**3+1)/x",
           "1/sqrt(sqrt(x)+1)"]
for txt in refused:
    try:
        pr = H.translate(H.g0.parse(txt))
        H.produce(pr)
        check(f"refuse {txt}", False)
    except H.Refuse as ex:
        check(f"refuse {txt}: {ex}", True)

# rule 3: a wrong translation (the content s dropped: sqrt(4P) read as y) must be refused
pr = H.translate(H.g0.parse("1/sqrt(4*x**3+4)"))
bad = H.Problem(pr.f, pr.written, sp.Integer(1), pr.P, ("inv", ("y",)))
try:
    H.g0.crosscheck(bad)
    check("rule 3 rejects a wrong translation", False)
except H.g0.Refuse as ex:
    check(f"rule 3 rejects a wrong translation: {ex}", True)

# the witness check itself rejects a forged witness (a wrong b)
pr = H.translate(H.g0.parse("x**2/sqrt(x**3+1)"))
c, cr = H.produce(pr)
forged = H.Cert(c.s, c.t, c.h, ("sol", sp.Integer(1)))
check("witness check rejects a wrong b", not witness_ok(pr, forged, cr))

print(f"{fails} failure(s)")
sys.exit(1 if fails else 0)
