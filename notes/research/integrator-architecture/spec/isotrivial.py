"""GAP-2 item (i): the isotrivial reduction for class C1 (ARCHITECTURE.md v2 §3.1, §4.4). Scratch.

C1: the curve E : y^2 = P(t) has CONSTANT coefficients (P in Q[t], squarefree, monic cubic), while the
divisor D lives over k = Q(x): D = (u, v) a Mumford pair with u, v in Q(x)[t]. Because E is constant,
every k-rational degree-0 class is the class of a constant point (E(Q-bar(x)) = E(Q-bar): a rational map
P^1 -> E is constant). So D - deg(u)(O) ~ (Q0) - (O) with Q0 in E(Q), and torsion of D is torsion of Q0,
decided by ADR 0020's machinery UNCHANGED. No specialization, no lemma S, no lemma I.

Certificate (witness only, rule 9c): Q0 = (t0, y0) in Q^2 and g = A + B*y with A, B in Q(x)[t].
Checker (exact; mirrors what a Lean checker would multiply and compare):
  c1  P has rational (x-free) coefficients, monic cubic, squarefree         [C1 membership]
  c2  (u, v) is a Mumford pair: u monic, squarefree, deg v < deg u, u | v^2 - P
  c3  Q0 in Q^2 lies on E, and u(t0) != 0                                   [no overlap; simplification]
  c4  N(g) = A^2 - B^2 P = c * u * (t - t0) with c in Q(x), c != 0          [zeros: deg u + 1 points]
  c5  A + B*v = 0 mod u                                                     [g vanishes on D, not on iota D]
  c6  A(t0) - B(t0)*y0 = 0                                                  [g vanishes at -Q0]
Then div(g) = D_aff + (-Q0) - (d+1)(O), hence class(D) = Q0.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from fractions import Fraction as Fr
from speccert import Family, check as spec_check, mul, torsion_order_Q

x, t = sp.symbols('x t')

def is_const(e):
    return x not in sp.sympify(e).free_symbols

def poly_t(e):
    return sp.Poly(sp.together(sp.sympify(e)), t, domain=sp.FractionField(sp.QQ, x))

def check(P, u, v, cert):
    """cert = (t0, y0, A, B). Returns (accepted, reason)."""
    try:
        t0, y0, A, B = cert
    except (TypeError, ValueError):
        return False, 'malformed'
    P, u, v, A, B = map(sp.sympify, (P, u, v, A, B))
    Pp = sp.Poly(P, t)
    if not (is_const(P) and Pp.degree() == 3 and Pp.LC() == 1):
        return False, 'c1: curve not a constant monic cubic (not C1)'
    if sp.degree(sp.gcd(Pp, Pp.diff(t)), t) != 0:
        return False, 'c1: P not squarefree'
    up, vp, Pk = poly_t(u), poly_t(v), poly_t(P)
    if up.LC() != 1 or up.degree() < 1 or vp.degree() >= up.degree():
        return False, 'c2: not a reduced Mumford pair shape'
    if not (vp**2 - Pk).rem(up).is_zero:
        return False, 'c2: u does not divide v^2 - P'
    if up.gcd(up.diff(t)).degree() != 0:
        return False, 'c2: u not squarefree'
    t0, y0 = sp.sympify(t0), sp.sympify(y0)
    if not (is_const(t0) and is_const(y0) and t0.is_rational and y0.is_rational):
        return False, 'c3: Q0 not in Q^2'
    if sp.simplify(y0**2 - P.subs(t, t0)) != 0:
        return False, 'c3: Q0 not on E'
    if sp.simplify(sp.sympify(u).subs(t, t0)) == 0:
        return False, 'c3: t0 is a root of u (overlap; refused)'
    Ap, Bp = poly_t(A), poly_t(B)
    N = Ap**2 - Bp**2 * Pk
    target = up * poly_t(t - t0)
    if N.is_zero:
        return False, 'c4: N(g) = 0'
    q, r = N.div(target)
    if not r.is_zero or q.degree() != 0:
        return False, 'c4: N(g) is not c * u * (t - t0)'
    if not (Ap + Bp * vp).rem(up).is_zero:
        return False, 'c5: g does not vanish on D'
    if sp.simplify(sp.sympify(A).subs(t, t0) - sp.sympify(B).subs(t, t0) * y0) != 0:
        return False, 'c6: g does not vanish at -Q0'
    return True, f'class(D) = Q0 = ({t0}, {y0})'

def produce(P, u, v):
    """Untrusted producer for deg u = 2: the line y = v(t) through D's two points meets E again at R;
    g = y - v, and class(D) = -R. Refuses when R is not constant (not isotrivial, or a bug)."""
    Pk, up, vp = poly_t(P), poly_t(u), poly_t(v)
    if up.degree() != 2:
        return None, 'producer handles deg u = 2 only (Cantor steps for higher degree: not prototyped)'
    q, r = (Pk - vp**2).div(up)
    if not r.is_zero or q.degree() != 1:
        return None, 'line does not meet E in D plus one point'
    tR = sp.simplify(-q.as_expr().subs(t, 0) / q.LC())
    yR = sp.simplify(sp.sympify(v).subs(t, tR))
    if not (is_const(tR) and is_const(yR)):
        return None, f'third point ({tR}, {yR}) is not constant: not isotrivial, use specialization'
    return (tR, -yR, -sp.sympify(v), 1), 'ok'

ok = True
def expect(c, what):
    global ok
    print(('  ok   ' if c else '  FAIL ') + what); ok &= bool(c)

print('== E1 (C1, non-torsion): y^2 = t^3 + t + 1, D cut out by the line y = x t + 1 ==')
P1 = t**3 + t + 1
u1, v1 = t**2 - x**2 * t + (1 - 2 * x), x * t + 1
c1, why = produce(P1, u1, v1)
expect(c1 is not None, f'producer: {why}, cert {c1}')
acc, why = check(P1, u1, v1, c1)
expect(acc, f'checker accepts: {why}')
# class(D) = Q0 = (0, -1); non-torsion by ADR 0020-style certificate on the constant curve
E1 = Family('E1 constant', 1, 1, c1[0], c1[1])
nt = next((c for p in (3, 5, 7, 11) for m in range(1, 40) for c in [(1, 1, p, m)] if spec_check(E1, c)[0]), None)
expect(nt is not None, f'Q0 non-torsion: ADR 0020-type certificate (x0 irrelevant, p, m) = {nt[2:] if nt else None}')

print('\n== E2 (C1, torsion): y^2 = t^3 + 1, D cut out by the line y = x (t + 1) ==')
P2 = t**3 + 1
u2, v2 = t**2 - (1 + x**2) * t + (1 - x**2), x * (t + 1)
c2, why = produce(P2, u2, v2)
acc2, why2 = check(P2, u2, v2, c2) if c2 else (False, why)
expect(acc2, f'checker accepts: {why2}')
Q0 = (Fr(int(sp.Rational(c2[0]).p), int(sp.Rational(c2[0]).q)), Fr(int(sp.Rational(c2[1]).p), int(sp.Rational(c2[1]).q)))
expect(torsion_order_Q(Q0, Fr(0)) == 2, f'Q0 = {c2[0], c2[1]} has order {torsion_order_Q(Q0, Fr(0))}: D is torsion of order 2 (exact; no lemma I)')

print('\n== E3 (non-isotrivial control, C2): y^2 = t^3 - t + x^2 ==')
P3 = t**3 - t + x**2
# D = (Q) + (Q') - 2(O) on the line y = x through (1, x): t^3 - t = 0 -> t in {0, 1, -1}; take u = t (t - 1)
c3, why3 = produce(P3, t * (t - 1), x)
expect(c3 is None, f'producer refuses on C2: {why3}')
acc3, why3b = check(P3, t * (t - 1), x, (0, 0, -x, 1))
expect(not acc3, f'checker refuses on C2: {why3b}')

print('\n== Forgeries and perturbations (each must be rejected) ==')
A1, B1 = c1[2], c1[3]
forg = [
    ('wrong Q0 (0, 1) instead of (0, -1)', (P1, u1, v1, (0, 1, A1, B1))),
    ('g perturbed: A = -(x t + 2)', (P1, u1, v1, (0, -1, -(x * t + 2), 1))),
    ('g = 0', (P1, u1, v1, (0, -1, 0, 0))),
    ('g vanishing on iota D (A = +v)', (P1, u1, v1, (0, -1, v1, 1))),
    ('non-constant Q0 (t0 = x)', (P1, u1, v1, (x, -1, A1, B1))),
    ('Q0 off the curve (0, 2)', (P1, u1, v1, (0, 2, A1, B1))),
    ('invalid Mumford pair (v + 1)', (P1, u1, v1 + 1, c1)),
    # scope refusals, not forgeries: valid divisors whose true class IS Q0, refused by a simplification
    ('SCOPE: non-squarefree u = t^2 (tangent at (0,1)); everything else passes', (P1, t**2, t / 2 + 1, (sp.Rational(1, 4), sp.Rational(-9, 8), -(t / 2 + 1), 1))),
    ('SCOPE: t0 = 0 a root of u = t(t - 1/4) (overlap); everything else passes', (P1, t * (t - sp.Rational(1, 4)), t / 2 + 1, (0, -1, -(t / 2 + 1), 1))),
    ('non-squarefree P: t^3 (cusp)', (t**3, u1, v1, c1)),
    ('extra zero: A, B with N(g) = c u (t - t0)(t - 5)', (P1, u1, v1, (0, -1, A1 * (t - 5), B1 * (t - 5)))),
    ('malformed certificate', (P1, u1, v1, (0, -1))),
]
for name, (P, u, v, cert) in forg:
    acc, why = check(P, u, v, cert)
    expect(not acc, f'{name}: rejected ({why})')

print('\nALL OK' if ok else '\nFAILURE'); sys.exit(0 if ok else 1)
