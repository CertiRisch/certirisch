"""Specialization certificates for non-torsion over Q(x) (architecture spike, GAP-2; scratch only).

Problem data (computed by a run from the integrand, rule 9c; here given directly):
  a curve  E_x : y^2 = t^3 + a(x) t + b(x),  a, b in Q[x]   (genus 1, short Weierstrass)
  a point  Q   = (tQ(x), yQ(x)) in Q(x)^2                     (the residue divisor's point)
Witness (all a certificate may carry):
  x0 in Q (the specialization), an odd prime p, a multiplier m >= 1.

Claim certified: Q has infinite order in E(Q(x)-bar).
Chain (ARCHITECTURE.md §3, GAP-2):
  (S) specialization at a good fibre x = x0 is a homomorphism E(Q(x)-bar) -> E0(Q-bar) with Q -> Q0
      [OUR READING, NOT PROVED; the lemma S5 would have to formalize];
  (K) Q0 non-torsion, because m*Q0 is a nonzero point of E0_1(Q_p) (x-coordinate not p-integral),
      and E_1(Q_p) has no torsion for odd p (ADR 0020's kernel_torsion_free, proved in Lean).
The checker below mirrors what a Lean checker would do: exact arithmetic only, no search.
"""
from fractions import Fraction as Fr
import sympy as sp

X = sp.symbols('x')

# ---------- exact elliptic arithmetic over Q (None = point at infinity) ----------

def on_curve(P, a, b):
    if P is None:
        return True
    t, y = P
    return y * y == t * t * t + a * t + b

def add(P, Q, a):
    if P is None: return Q
    if Q is None: return P
    (t1, y1), (t2, y2) = P, Q
    if t1 == t2 and y1 == -y2:
        return None
    lam = (3 * t1 * t1 + a) / (2 * y1) if P == Q else (y2 - y1) / (t2 - t1)
    t3 = lam * lam - t1 - t2
    return (t3, lam * (t1 - t3) - y1)

def mul(n, P, a):
    R, A = None, P
    while n:
        if n & 1: R = add(R, A, a)
        A = add(A, A, a); n >>= 1
    return R

def vp(q, p):
    """p-adic valuation of a nonzero rational."""
    q = Fr(q); v = 0
    n, d = q.numerator, q.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, int(n ** 0.5) + 1))

# ---------- the family over Q(x) ----------

class Family:
    def __init__(self, name, a, b, tQ, yQ):
        self.name = name
        self.a, self.b = sp.Poly(a, X, domain='QQ'), sp.Poly(b, X, domain='QQ')
        # canonical form: cancel common factors (rule 9b: non-canonical encodings are normalized)
        self.tQ, self.yQ = sp.cancel(sp.sympify(tQ)), sp.cancel(sp.sympify(yQ))

    def disc(self):  # 4a^3 + 27b^2 (nonzero iff the fibre is smooth)
        return 4 * self.a ** 3 + 27 * self.b ** 2

    def point_on_curve(self):
        r = sp.cancel(self.yQ ** 2 - (self.tQ ** 3 + self.a.as_expr() * self.tQ + self.b.as_expr()))
        return r == 0

    def fibre(self, x0):
        """(a0, b0, Q0) at x = x0, or a reason the specialization is not admissible."""
        x0 = Fr(x0)
        ev = lambda P: Fr(P.eval(sp.Rational(x0.numerator, x0.denominator)))
        if ev(self.disc()) == 0:
            return None, 'bad fibre (disc(x0) = 0)'
        a0, b0 = ev(self.a), ev(self.b)
        Q0 = []
        for c in (self.tQ, self.yQ):
            n, d = sp.fraction(c)
            dv = sp.Poly(d, X, domain='QQ').eval(sp.Rational(x0.numerator, x0.denominator))
            if dv == 0:
                return None, 'point does not specialize (denominator vanishes at x0)'
            nv = sp.Poly(n, X, domain='QQ').eval(sp.Rational(x0.numerator, x0.denominator))
            Q0.append(Fr(int(sp.Rational(nv / dv).p), int(sp.Rational(nv / dv).q)))
        return (a0, b0, tuple(Q0)), None

# ---------- the checker ----------

def check(fam, cert):
    """cert = (x0num, x0den, p, m). Returns (accepted, reason)."""
    try:
        x0n, x0d, p, m = cert
    except (TypeError, ValueError):
        return False, 'malformed certificate'
    if not all(isinstance(v, int) for v in cert):
        return False, 'non-integer field'
    if x0d == 0:
        return False, 'x0 has zero denominator'
    if not fam.point_on_curve():
        return False, 'Q is not on E over Q(x)'
    if not (is_prime(p) and p != 2):
        return False, 'p is not an odd prime'
    if m < 1:
        return False, 'm < 1'
    data, why = fam.fibre(Fr(x0n, x0d))
    if data is None:
        return False, why
    a0, b0, Q0 = data
    if not on_curve(Q0, a0, b0):  # cannot happen if point_on_curve; kept as a guard
        return False, 'Q0 not on E0'
    if (a0 != 0 and vp(a0, p) < 0) or (b0 != 0 and vp(b0, p) < 0):
        return False, 'E0 not p-integral'
    R = mul(m, Q0, a0)
    if R is None:
        return False, 'm*Q0 = O'
    if R[0] == 0 or vp(R[0], p) >= 0:
        return False, 'm*Q0 not in E0_1(Q_p) (x-coordinate p-integral)'
    return True, f'm*Q0 has v_p(x) = {vp(R[0], p)}'

# ---------- the producer (untrusted) ----------

def order_mod_p(Q0, a0, b0, p, bound):
    """Order of Q0 in E0(F_p) (good reduction at p assumed), or None."""
    A, B = a0.numerator * pow(a0.denominator, -1, p) % p, b0.numerator * pow(b0.denominator, -1, p) % p
    if (4 * A ** 3 + 27 * B ** 2) % p == 0:
        return None
    if Q0[0].denominator % p == 0 or Q0[1].denominator % p == 0:
        return None
    P = (Q0[0].numerator * pow(Q0[0].denominator, -1, p) % p, Q0[1].numerator * pow(Q0[1].denominator, -1, p) % p)
    def addp(U, V):
        if U is None: return V
        if V is None: return U
        if U[0] == V[0] and (U[1] + V[1]) % p == 0: return None
        if U == V: lam = (3 * U[0] ** 2 + A) * pow(2 * U[1], -1, p) % p
        else: lam = (V[1] - U[1]) * pow(V[0] - U[0], -1, p) % p
        t = (lam * lam - U[0] - V[0]) % p
        return (t, (lam * (U[0] - t) - U[1]) % p)
    R, n = P, 1
    while R is not None:
        R = addp(R, P); n += 1
        if n > bound: return None
    return n

def torsion_order_Q(Q0, a0):
    """Exact order of Q0 in E0(Q) if <= 12 (Mazur: every rational torsion point has order <= 12)."""
    for n in range(1, 13):
        if mul(n, Q0, a0) is None:
            return n
    return None

def heights(H):
    out = []
    for d in range(1, H + 1):
        for n in range(-H, H + 1):
            if Fr(n, d).denominator == d:
                out.append(Fr(n, d))
    return out

def produce(fam, H=4, primes=(3, 5, 7, 11, 13, 17, 19, 23)):
    """First certificate found, plus a log of every x0 tried (survey of failures)."""
    log = []
    found = None
    for x0 in heights(H):
        data, why = fam.fibre(x0)
        if data is None:
            log.append((x0, why)); continue
        a0, b0, Q0 = data
        tor = torsion_order_Q(Q0, a0)
        if tor is not None:
            log.append((x0, f'specialization torsion, order {tor}')); continue
        cert = None
        for p in primes:
            if (a0 != 0 and vp(a0, p) < 0) or (b0 != 0 and vp(b0, p) < 0):
                continue
            m = order_mod_p(Q0, a0, b0, p, p + 1 + 2 * int(p ** 0.5) + 2)
            if m is None:
                continue
            c = (x0.numerator, x0.denominator, p, m)
            if check(fam, c)[0]:
                cert = c; break
        log.append((x0, f'certificate {cert}' if cert else 'non-torsion over Q, no certificate within the primes'))
        if cert and found is None:
            found = cert
    return found, log

# ---------- torsion over Q(x): the 'yes' witness ----------

def generic_mul(n, fam):
    """n*Q over Q(x), exactly (sympy cancel); None = O."""
    a = fam.a.as_expr()
    def g_add(P, Q):
        if P is None: return Q
        if Q is None: return P
        (t1, y1), (t2, y2) = P, Q
        if sp.cancel(t1 - t2) == 0 and sp.cancel(y1 + y2) == 0: return None
        if sp.cancel(t1 - t2) == 0: lam = sp.cancel((3 * t1 ** 2 + a) / (2 * y1))
        else: lam = sp.cancel((y2 - y1) / (t2 - t1))
        t3 = sp.cancel(lam ** 2 - t1 - t2)
        return (t3, sp.cancel(lam * (t1 - t3) - y1))
    R = None
    for _ in range(n):
        R = g_add(R, (fam.tQ, fam.yQ))
    return R

def check_torsion_witness(fam, n):
    return fam.point_on_curve() and n >= 1 and generic_mul(n, fam) is None
