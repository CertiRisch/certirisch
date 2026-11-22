"""The first constructed non-elementary integrand with an x-dependent residue divisor, and its
elementary twin (torsion divisor). theta = e^x, k = Q(x), K = k(theta)[y]/(y^2 - P).

N1 (expected notElementary):  P = theta^3 - theta + x^2,       Q = (1, x)  non-torsion (FA)
    g = x*theta / (2*y*(theta - 1))
N2 (expected integral):       P = (theta - 1)^3 + x^2,         Q = (1, x)  3-torsion
    h = x*theta / (2*y*(theta - 1)) - 1/(3*y)  =  D[ (1/6) log((y - x)/(y + x)) ]

Bronstein 1990's residue analogue at a normal place p over the irreducible P_p(theta):
    tau_p(f) = value at p of  f * P_p / D(P_p)       (Def. 2.3, p.135; simple poles, unramified)
Here P_p = theta - 1, D(theta - 1) = theta (theta' = theta), so tau = [x/(2y)] at y = +-x.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from speccert import Family, produce, check, X

x = X
th, Y = sp.symbols('theta y')
ok = True
def expect(c, what):
    global ok
    print(('  ok   ' if c else '  FAIL ') + what); ok &= bool(c)

def D(expr, P):
    """The derivation on k(theta)[y]/(y^2 - P): x' = 1, theta' = theta, y' = D(P)/(2y)."""
    Pd = sp.diff(P, x) + th * sp.diff(P, th)
    return sp.diff(expr, x) + th * sp.diff(expr, th) + sp.diff(expr, Y) * Pd / (2 * Y)

for name, P, f, expected in [
    ('N1', th**3 - th + x**2, x * th / (2 * Y * (th - 1)), 'notElementary'),
    ('N2', (th - 1)**3 + x**2, x * th / (2 * Y * (th - 1)) - 1 / (3 * Y), 'integral'),
]:
    print(f'\n{name}: y^2 = {P}, integrand {f}  (expected {expected})')
    expect(sp.expand(P.subs(th, 1) - x**2) == 0, 'Q = (1, x) lies on the curve over Q(x)')
    # tau at the two places over theta = 1 (y = +x, y = -x): f * (theta - 1) / D(theta - 1)
    core = sp.cancel(f * (th - 1) / th)
    taus = [sp.simplify(core.subs({th: 1, Y: s * x})) for s in (1, -1)]
    expect(taus == [sp.Rational(1, 2), -sp.Rational(1, 2)], f'tau at (1, x), (1, -x) = {taus} (constants)')
    # no other finite poles with theta != 0: the only denominators are y and (theta - 1)
    den = sp.fraction(sp.together(f))[1]
    expect(sp.degree(den, th) == 1,  # weak check: theta-degree 1; the pole analysis is the argument below
           f'denominator {sp.factor(den)}: poles only over theta = 1 and at the branch points (y = 0)')
    # at branch points y = 0 (ramification 2, uniformizer y): f has a simple pole in y, P_p has a
    # double zero, so f * P_p / D(P_p) -> 0: tau = 0 there (argument, not computed)
    # special places: theta = 0 (f vanishes there for N1; N2's -1/(3y) is regular, value -1/(3*(+-y0)))
    print(f'    at theta = 0: f = {sp.simplify(f.subs(th, 0))}')
    if name == 'N2':
        F = sp.Rational(1, 6) * sp.log((Y - x) / (Y + x))
        diff = sp.simplify(sp.cancel((D(F, P) - f).subs(Y**2, P)))
        # reduce modulo y^2 = P with y a symbol: substitute a numeric check too
        yv = sp.sqrt(P)
        num = [abs(sp.N((D(F, P) - f).subs(Y, yv).subs({th: sp.exp(x0), x: x0}), 30)) for x0 in (sp.Rational(1, 3), sp.Rational(7, 5))]
        expect(all(v < 1e-25 for v in num), f'D[(1/6) log((y-x)/(y+x))] = h at two points (residuals {[f"{float(v):.1e}" for v in num]})')
        # negative control: N1's integrand is NOT this derivative on N2's curve
        g1 = x * th / (2 * Y * (th - 1))
        num2 = abs(sp.N((D(F, P) - g1).subs(Y, yv).subs({th: sp.exp(sp.Rational(1, 3)), x: sp.Rational(1, 3)}), 30))
        expect(num2 > 1e-5, 'negative control: without the -1/(3y) term the identity fails')

print('\nN1: the residue divisor is (1/2)[(Q) - (-Q)], whose class is 2Q in E(k-bar) (x-dependent: Q = (1, x)); non-torsion iff Q is.')
FA = Family('FA', -1, x**2, 1, x)
cert, _ = produce(FA, H=2)
expect(cert is not None and check(FA, cert)[0], f'Q non-torsion over Q(x): specialization certificate {cert} (x0, p, m)')
FT2 = Family('N2 in u = theta - 1: y^2 = u^3 + x^2, Q = (0, x)', 0, x**2, 0, x)
from speccert import check_torsion_witness
expect(check_torsion_witness(FT2, 3), 'N2: Q is 3-torsion over Q(x) (yes witness n = 3), matching the log (y - x)/(y + x)')
print('\nALL OK' if ok else '\nFAILURE'); sys.exit(0 if ok else 1)
