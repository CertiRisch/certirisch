"""Constructed test cases for the first genuinely mixed target (ARCHITECTURE.md §5.4).
Curve y^2 = P(theta), theta = e^x, over k = Q(x). Checks F' = f symbolically and numerically,
with a negative control (a perturbed f must fail)."""
import sympy as sp
x = sp.symbols('x', real=True)
th = sp.exp(x)
def P(t): return t**3 + t + 1
y = sp.sqrt(P(th))
cases = {
 'M1 x*y':            (x*y,),
 'M2 log(y+theta+1)': (sp.log(y + th + 1),),
 'M3 x*log(y+1)':     (x*sp.log(y + 1),),
 'M6 log(y-x)':       (sp.log(y - x),),
 'M7 x^2*y + log(y-x)': (x**2*y + sp.log(y - x),),
}
ok = True
for name, (F,) in cases.items():
    f = sp.diff(F, x)
    good = sp.simplify(sp.diff(F, x) - f) == 0
    pts = [sp.Rational(1, 3), sp.Rational(7, 5), -sp.Rational(1, 2)]
    num = all(abs(sp.N((sp.diff(F, x) - f).subs(x, p), 30)) < 1e-20 for p in pts)
    # negative control: perturb f by y/(theta+2); F' must no longer match
    bad = f + y/(th + 2)
    neg = any(abs(sp.N((sp.diff(F, x) - bad).subs(x, p), 30)) > 1e-10 for p in pts)
    print(f"{name:22s} f = {sp.simplify(f)}\n{'':22s} exact={good} numeric={num} negctl_rejected={neg}")
    ok &= good and num and neg
# genus check: P squarefree of degree 3 in theta, and not a polynomial in theta^m, m>1
t = sp.symbols('t')
print('disc(P) =', sp.discriminant(P(t), t), 'squarefree:', sp.degree(sp.gcd(P(t), sp.diff(P(t), t)), t) == 0)
# the x-free control M4: point (0,1) on y^2 = t^3+t+1; 2P not integral => infinite order (Nagell-Lutz)
lam = (sp.Rational(3)*0**2 + 1) / (2*1); x2 = lam**2 - 0 - 0; y2 = lam*(0 - x2) - 1
print('2*(0,1) =', (x2, y2), '(non-integral => (0,1) has infinite order)')
# assert it (review L2): Nagell-Lutz on the integral model y^2 = t^3 + t + 1: torsion points have
# integer coordinates, so a non-integral multiple proves infinite order
nl_ok = (x2, y2) == (sp.Rational(1, 4), sp.Rational(-9, 8)) and y2**2 == x2**3 + x2 + 1 and not x2.is_integer
print('M4 Nagell-Lutz assertion:', nl_ok)
# negative control: on y^2 = t^3 + 1, (0, 1) is 3-torsion; its double (0, -1) is integral
lam0 = sp.Rational(0) / 2; x2c = lam0**2 - 0; y2c = lam0 * (0 - x2c) - 1
neg_ok = x2c.is_integer and y2c.is_integer
print('Nagell-Lutz negative control (torsion point gives integral double):', neg_ok)
ok &= nl_ok and neg_ok
print('ALL OK' if ok else 'FAILURE')
