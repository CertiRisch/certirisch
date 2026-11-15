"""G3 prototype (scratch; untrusted producer + mirror checker): certified bases of L(D).

Producer: Hess, JSC 33 (2002), Thm 5.1 (p.431) by its constructive proof: a k[x]-basis v of the
finite ideal I = (D_S)^-1, an o_inf-basis b of the infinite ideal J = (D^S)^-1, and the column
reduction of the transition matrix (Section 4, Cor. 4.3/4.4, p.430), giving v_j and d_j with
x^d_j v_j an o_inf-basis of J. Then L(D) = span_Q { x^i v_j : 0 <= i <= d_j }.

Checker (multiplications and comparisons only; a mirror of a Lean checker to be written):
  K1  fibres: every listed fibre (finite pi, and infinity) has sum e_P * deg(mu_P)/deg(pi) = n.
      (In Lean: G2's checkFibre / S8, S9.)
  K2  membership: ord_P(v_j) >= -D(P) at every place over a pi in Pi; ord_Q(x^d_j v_j) >= -D(Q)
      at every infinite place Q.
  K3  v_j = delta^-1 sum_k N_kj B_k with N polynomial and delta a product of primes in Pi
      (so v_j is integral off Pi).
  K4  N S = h delta I with S polynomial and h a product of primes in Pi; g = prod pi^g_pi with
      g_pi e_P >= D(P) for every finite P (so z in L(D) => g z integral).
  K5  for each pi in Pi: Psi_pi (the s^k coefficients, k in [-D(P), -D(P)+e_P), of eps_P(x^i v_j),
      i < deg pi, over all P | pi) has a left inverse L_pi: L_pi Psi_pi = Id.
  K6  at infinity: Psi_inf (the same, of eps_Q(x^d_j v_j)) has a left inverse.
  Every place in supp D lies in a listed fibre (D is given on the listed places).

Completeness argument (to be proved in Lean): z in L(D) => g z in O => z = sum lambda_j v_j with
lambda_j = (S beta)_j / (g h); for each pi | g h the key lemma (K2, K5) gives v_pi(lambda_j) >= 0,
so lambda_j in Q[x]; then the key lemma at infinity (K2, K6) on b_j = x^d_j v_j gives
deg lambda_j <= d_j.
Key lemma: if z = sum mu_j b_j (mu_j in Q(x)), ord_P(z) >= -a_P and ord_P(b_j) >= -a_P for all P|pi,
and Psi_pi injective, then v_pi(mu_j) >= 0 for all j. (If m = min v_pi(mu_j) < 0, then
w = pi^-m z = sum c_j b_j + pi(...) with c != 0 of degree < deg pi, and ord_P(sum c_j b_j) >= e_P - a_P
for every P | pi, so Psi_pi c = 0.)
"""
from fractions import Fraction as Fr
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import maxcert as MC  # noqa: E402
import sympy as sp  # noqa: E402

x = MC.x
A, K = MC.A, MC.K
z_ = sp.Symbol("z")


# ------------------------------------------------------------------ the number field Q[z]/(mu)
class NF:
    def __init__(self, mu):
        """mu: sympy expr in z, monic irreducible over Q."""
        P = sp.Poly(mu, z_)
        assert P.LC() == 1
        self.mu = [Fr(int(c.p), int(c.q)) for c in [sp.Rational(c) for c in P.all_coeffs()[::-1]]]
        self.d = P.degree()
        self.mu_expr = mu

    def zero(self):
        return (Fr(0),) * self.d

    def one(self):
        return (Fr(1),) + (Fr(0),) * (self.d - 1)

    def of(self, e):
        """sympy expr in z (rational coefficients) -> element"""
        e = sp.together(sp.sympify(e))
        num, den = sp.fraction(e)
        if den.has(z_):
            num = sp.expand(num * sp.invert(den, self.mu_expr, z_))
            den = 1
        e = sp.expand(num / den)
        r = sp.Poly(sp.rem(e, self.mu_expr, z_), z_)
        cs = [sp.Rational(c) for c in r.all_coeffs()[::-1]]
        out = [Fr(0)] * self.d
        for i, c in enumerate(cs):
            out[i] = Fr(int(c.p), int(c.q))
        return tuple(out)

    def ofq(self, q):
        return (Fr(q),) + (Fr(0),) * (self.d - 1)

    def add(self, a, b):
        return tuple(u + v for u, v in zip(a, b))

    def neg(self, a):
        return tuple(-u for u in a)

    def sub(self, a, b):
        return tuple(u - v for u, v in zip(a, b))

    def mul(self, a, b):
        d = self.d
        p = [Fr(0)] * (2 * d - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    if v:
                        p[i + j] += u * v
        for k in range(2 * d - 2, d - 1, -1):
            c = p[k]
            if c:
                p[k] = Fr(0)
                for i in range(d):
                    p[k - d + i] -= c * self.mu[i]
        return tuple(p[:d])

    def is0(self, a):
        return not any(a)

    def to_expr(self, a):
        return sum(sp.Rational(c.numerator, c.denominator) * z_ ** i for i, c in enumerate(a))

    def inv(self, a):
        assert not self.is0(a)
        if self.d == 1:
            return (1 / a[0],)
        return self.of(sp.invert(self.to_expr(a), self.mu_expr, z_))


# ------------------------------------------------------------------ truncated Laurent series in s
class LS:
    """sum c[i] s^(v+i), known for orders < v + len(c) (the absolute precision)."""

    def __init__(self, F, v, c):
        self.F, self.v, self.c = F, v, list(c)

    @property
    def prec(self):
        return self.v + len(self.c)

    def coeff(self, k):
        assert k < self.prec, f"coefficient {k} beyond precision {self.prec}"
        if k < self.v:
            return self.F.zero()
        return self.c[k - self.v]

    def trunc(self, p):
        p = min(p, self.prec)
        if p <= self.v:
            return LS(self.F, p, [])
        return LS(self.F, self.v, self.c[:p - self.v])

    def add(self, o):
        F = self.F
        p = min(self.prec, o.prec)
        v = min(self.v, o.v)
        if p <= v:
            return LS(F, p, [])
        return LS(F, v, [F.add(self.coeff(k), o.coeff(k)) for k in range(v, p)])

    def neg(self):
        return LS(self.F, self.v, [self.F.neg(a) for a in self.c])

    def scale(self, a):
        return LS(self.F, self.v, [self.F.mul(a, u) for u in self.c])

    def shift(self, k):
        return LS(self.F, self.v + k, self.c)

    def mul(self, o):
        F = self.F
        a, b = self.normalize(), o.normalize()
        if not a.c or not b.c:
            return LS(F, a.v + b.v, [])
        self, o = a, b
        p = min(self.v + o.prec, o.v + self.prec)
        v = self.v + o.v
        n = max(p - v, 0)
        out = [F.zero() for _ in range(n)]
        for i, a in enumerate(self.c[:n]):
            if F.is0(a):
                continue
            for j, b in enumerate(o.c[:n - i]):
                if not F.is0(b):
                    out[i + j] = F.add(out[i + j], F.mul(a, b))
        return LS(F, v, out)

    def normalize(self):
        k = 0
        while k < len(self.c) and self.F.is0(self.c[k]):
            k += 1
        return LS(self.F, self.v + k, self.c[k:])

    def order(self):
        """the exact order, or None if all known coefficients vanish"""
        s = self.normalize()
        return s.v if s.c else None

    def inv(self):
        F = self.F
        s = self.normalize()
        assert s.c, "inverse of a series with no known nonzero coefficient"
        r = len(s.c)
        a0i = F.inv(s.c[0])
        out = [a0i]
        for k in range(1, r):
            acc = F.zero()
            for i in range(1, k + 1):
                acc = F.add(acc, F.mul(s.c[i], out[k - i]))
            out.append(F.neg(F.mul(a0i, acc)))
        return LS(F, -s.v, out)


def ls_const(F, a, prec):
    return LS(F, 0, [a] + [F.zero()] * (prec - 1)) if prec > 0 else LS(F, prec, [])


# ------------------------------------------------------------------ places
class Place:
    """A place of F = Q(x)[y]/(f): residue field Q[z]/(mu); x = alpha + c s^e (finite) or
    x = 1/(c s^e) (infinite); y = s^m Z(s) with Z(0) = z0 a simple root of the normalized equation.
    `prec` is the working precision of the s-series (relative)."""

    def __init__(self, C, mu, alpha, e, c, m, z0, infinite=False, prec=40, name=""):
        self.C, self.F = C, NF(mu)
        F = self.F
        self.alpha, self.c = F.of(alpha), F.of(c)
        self.e, self.m, self.infinite, self.name = e, m, infinite, name
        self.prec = prec
        # x(s)
        if infinite:
            xs = LS(F, 0, [F.zero()] * e + [self.c] + [F.zero()] * (prec - 1)).inv()
        else:
            xs = LS(F, 0, [self.alpha] + [F.zero()] * (e - 1) + [self.c] + [F.zero()] * (prec + 10))
        self.xs = xs
        # coefficients of f in y as series
        self.acs = [self.eval_poly(C.a[i]) for i in range(C.n)] + [ls_const(F, F.one(), prec + 40)]
        self.Z = self.newton(F.of(z0))
        self.ys = self.Z.shift(m)

    def eval_poly(self, k):
        """series of a rational function k in Q(x) at x = x(s)"""
        F = self.F
        num, den = K.numer(k), K.denom(k)
        return self.eval_A(num).mul(self.eval_A(den).inv())

    def eval_A(self, p):
        F = self.F
        cs = [sp.Rational(c) for c in sp.Poly(A.to_sympy(p), x).all_coeffs()]
        acc = ls_const(F, F.zero(), self.prec + 40)
        for c in cs:  # Horner
            acc = acc.mul(self.xs).add(ls_const(F, F.ofq(Fr(int(c.p), int(c.q))), self.prec + 40))
        return acc

    def G(self, Zs):
        """f(x(s), s^m Z(s))"""
        Ys = Zs.shift(self.m)
        acc = self.acs[-1]
        for i in range(self.C.n - 1, -1, -1):
            acc = acc.mul(Ys).add(self.acs[i])
        return acc

    def Gp(self, Zs):
        """d/dZ of f(x(s), s^m Z) = s^m f_y"""
        Ys = Zs.shift(self.m)
        n = self.C.n
        acc = self.acs[-1].scale(self.F.ofq(n))
        for i in range(n - 1, 0, -1):
            acc = acc.mul(Ys).add(self.acs[i].scale(self.F.ofq(i)))
        return acc.shift(self.m)

    def newton(self, z0):
        F = self.F
        P = self.prec + 30
        Zs = LS(F, 0, [z0] + [F.zero()] * (P - 1))
        w = self.wnorm()
        for it in range(14):
            g = self.G(Zs)
            o = g.order()
            if o is None or o >= w + self.prec + 5:
                break
            corr = g.mul(self.Gp(Zs).inv())
            assert corr.order() is None or corr.order() >= 1, (self.name, "not a simple root")
            Zs = Zs.add(corr.neg()).normalize()
            Zs = LS(F, Zs.v, (Zs.c + [F.zero()] * P)[:P - Zs.v])
        else:
            raise AssertionError(f"{self.name}: Newton did not converge")
        assert Zs.v == 0 and F.is0(F.sub(Zs.coeff(0), z0)), self.name
        return Zs

    def wnorm(self):
        """order of G at Z = generic constant: min over i of ord(a_i) + i m"""
        return min(self.acs[i].order() + i * self.m for i in range(self.C.n + 1)
                   if self.acs[i].order() is not None)

    def series(self, u):
        """eps(u) for u in F given as a K-vector over 1, y, ..., y^(n-1)"""
        acc = None
        Yp = ls_const(self.F, self.F.one(), self.prec + 40)
        for i in range(self.C.n):
            if u[i] != K.zero:
                t = self.eval_poly(u[i]).mul(Yp)
                acc = t if acc is None else acc.add(t)
            Yp = Yp.mul(self.ys)
        if acc is None:
            return LS(self.F, 10 ** 6, [])
        return acc

    def deg(self):
        return self.F.d


class Fibre:
    def __init__(self, pi, places):
        """pi: A element (finite fibre) or None (infinity); places: list of Place"""
        self.pi, self.places = pi, places

    def degpi(self):
        return 1 if self.pi is None else A.to_sympy(self.pi).as_poly(x).degree()


# ------------------------------------------------------------------ elements and lattices
def kvec_mul(C, u, v):
    return C.mul(u, v)


def xpow_vec(n, i):
    v = [K.zero] * n
    v[0] = K.convert(A.from_sympy(x ** i)) if i >= 0 else K.one / K.convert(A.from_sympy(x ** (-i)))
    return v


def scal(k, u):
    return [k * a for a in u]


def vadd(u, v):
    return [a + b for a, b in zip(u, v)]


def Kpow_x(i):
    return K.convert(A.from_sympy(x ** i)) if i >= 0 else K.one / K.convert(A.from_sympy(x ** (-i)))


def ord_at(P, u):
    return P.series(u).order()


def psi_matrix(fib, D, elems, use_x=True):
    """Psi: columns indexed by (j, i), i < deg pi (x^i elems[j]); rows by (P, k, r): the theta^r
    coordinate of the s^k coefficient, k in [-D(P), -D(P)+e_P)."""
    dpi = fib.degpi() if use_x else 1
    cols = []
    for j, u in enumerate(elems):
        for i in range(dpi):
            xi = Kpow_x(i)
            ui = scal(xi, u)
            col = []
            for P in fib.places:
                a = D.get(P.name, 0)
                s = P.series(ui)
                for k in range(-a, -a + P.e):
                    col.extend(s.coeff(k))
            cols.append(col)
    rows = len(cols[0])
    return sp.Matrix(rows, len(cols), lambda r, c: sp.Rational(cols[c][r].numerator,
                                                              cols[c][r].denominator))


def kernel_vec(Psi):
    ns = Psi.nullspace()
    return ns[0] if ns else None


def poly_of_vec(cvec, dpi):
    """c_j(x) = sum_i c[(j,i)] x^i"""
    n = len(cvec) // dpi
    return [sum(cvec[j * dpi + i] * x ** i for i in range(dpi)) for j in range(n)]


# ------------------------------------------------------------------ helpers over Q[x], Q(x)
def Apoly(e):
    return A.from_sympy(sp.expand(e))


def Kx(e):
    return K.convert(Apoly(e))


def kdeg(k):
    """deg of a rational function (num - den); None for 0"""
    if k == K.zero:
        return None
    return A.to_sympy(K.numer(k)).as_poly(x).degree() - A.to_sympy(K.denom(k)).as_poly(x).degree()


def klc(k):
    return sp.Rational(sp.Poly(A.to_sympy(K.numer(k)), x).LC()) / \
        sp.Rational(sp.Poly(A.to_sympy(K.denom(k)), x).LC())


def pi_pow(pis, exps):
    acc = A.one
    for p, k in zip(pis, exps):
        acc = acc * p ** k
    return acc


def mult_in(p, pi):
    """the multiplicity of pi in the polynomial p (A elements)"""
    k = 0
    while True:
        q, r = A.div(p, pi)
        if r != A.zero:
            return k
        p, k = q, k + 1


def kmat(rows):
    return [list(r) for r in rows]


def matcol(Mx, j):
    return [Mx[i][j] for i in range(len(Mx))]


def cols_to_mat(cols):
    n = len(cols[0])
    return [[cols[j][i] for j in range(len(cols))] for i in range(n)]


def Cf_of(C):
    n = C.n
    best = 0
    for i in range(n):
        if C.a[i] != K.zero:
            d = kdeg(C.a[i])
            best = max(best, -(-d // (n - i)))
    return best


# ------------------------------------------------------------------ the producer (Hess, untrusted)
def saturate_finite(C, fib, D, M):
    pi = fib.pi
    dpi = fib.degpi()
    pis = A.to_sympy(pi)
    steps = 0
    while True:
        Psi = psi_matrix(fib, D, M)
        c = kernel_vec(Psi)
        if c is None:
            return M, steps
        cs = poly_of_vec(list(c), dpi)
        j0 = next(j for j in range(len(cs)) if sp.expand(cs[j]) != 0)
        u = sp.invert(cs[j0], pis, x) if dpi > 1 else 1 / cs[j0]
        cp = [sp.rem(sp.expand(u * cj), pis, x) for cj in cs]
        w = [K.zero] * C.n
        for j, cj in enumerate(cp):
            if cj != 0:
                w = vadd(w, scal(K.from_sympy(sp.expand(cj)), M[j]))
        M = list(M)
        M[j0] = scal(K.one / K.convert(pi), w)
        steps += 1


def saturate_inf(C, fib, D, M):
    steps = 0
    while True:
        Psi = psi_matrix(fib, D, M, use_x=False)
        c = kernel_vec(Psi)
        if c is None:
            return M, steps
        j0 = next(j for j in range(len(c)) if c[j] != 0)
        w = [K.zero] * C.n
        for j, cj in enumerate(c):
            if cj != 0:
                w = vadd(w, scal(K.convert(sp.Rational(cj) / c[j0]), M[j]))
        M = list(M)
        M[j0] = scal(Kx(x), w)
        steps += 1


def finite_basis(C, B, fibres, D):
    pis = [f.pi for f in fibres]
    gneg = []
    for f in fibres:
        gneg.append(max([0] + [-(-max(0, -D.get(P.name, 0)) // P.e) for P in f.places]))
    g = pi_pow(pis, gneg)
    M = [scal(K.convert(g), matcol(B, j)) for j in range(C.n)]
    for f in fibres:
        M, _ = saturate_finite(C, f, D, M)
    return M


def infinite_basis(C, finf, D):
    Cf = Cf_of(C)
    kinf = max([0] + [-(-max(0, -D.get(Q.name, 0)) // Q.e) for Q in finf.places])
    M = []
    for j in range(C.n):
        v = [K.zero] * C.n
        v[j] = Kpow_x(-Cf * j - kinf)
        M.append(v)
    M, _ = saturate_inf(C, finf, D, M)
    return M


def reduce_columns(Mx, V):
    """Hess Section 4: column reduction of Mx (K entries; (b) Mx = (v)), applying the same column
    operations to the list V of elements. Returns (Mx', V', degs)."""
    n = len(Mx)
    Mx = [list(r) for r in Mx]
    V = [list(v) for v in V]
    while True:
        degs = [max(kdeg(Mx[i][j]) for i in range(n) if Mx[i][j] != K.zero) for j in range(n)]
        H = sp.Matrix(n, n, lambda i, j: klc(Mx[i][j]) if Mx[i][j] != K.zero and
                      kdeg(Mx[i][j]) == degs[j] else 0)
        ns = H.nullspace()
        if not ns:
            return Mx, V, degs
        a = ns[0]
        js = [j for j in range(n) if a[j] != 0]
        j0 = max(js, key=lambda j: degs[j])
        for j in js:
            if j == j0:
                continue
            fac = K.convert(sp.Rational(a[j] / a[j0])) * Kpow_x(degs[j0] - degs[j])
            for i in range(n):
                Mx[i][j0] = Mx[i][j0] + fac * Mx[i][j]
            V[j0] = vadd(V[j0], scal(fac, V[j]))


def produce(C, B, fibres, finf, D):
    """the certificate (witnesses only): N, delta exps, d, S, h exps, g exps, L_pi, L_inf"""
    n = C.n
    pis = [f.pi for f in fibres]
    v = finite_basis(C, B, fibres, D)
    b = infinite_basis(C, finf, D)
    Vm = cols_to_mat(v)
    Bm = cols_to_mat(b)
    T = MC.kmat_mul(MC.kmat_inv(Bm), Vm)
    T, v, degs = reduce_columns(T, v)
    d = [-dg for dg in degs]
    return finish(C, B, fibres, finf, D, v, d)


def finish(C, B, fibres, finf, D, v, d, lenient=False):
    """the witnesses for a given (v, d); with lenient=True (a forger), a singular Psi gets a zero
    matrix and unsupported denominators are kept as they are (the checker must refuse)."""
    n = C.n
    pis = [f.pi for f in fibres]
    # N, delta: v_j = delta^-1 sum_k N_kj B_k
    Binv = MC.kmat_inv(B)
    coords = [MC.coords(B, Binv, vj) for vj in v]           # coords[j][k]
    den = A.one
    for cj in coords:
        for a in cj:
            den = A.lcm(den, K.denom(a))
    dexp = [mult_in(den, p) for p in pis]
    delta = pi_pow(pis, dexp)
    ok = A.div(delta, den)[1] == A.zero and A.to_sympy(A.div(delta, den)[0]).is_number
    if not ok and not lenient:
        raise AssertionError("denominator not supported on Pi")
    Nm = [[(MC.toA(coords[j][k] * K.convert(delta)) if MC.is_poly(coords[j][k] * K.convert(delta))
            else A.zero) for j in range(n)] for k in range(n)]
    # S = h delta N^-1, h the least Pi-product making it polynomial
    NK = [[K.convert(e) for e in r] for r in Nm]
    try:
        Ninv = MC.kmat_inv(NK)
    except Exception:
        if not lenient:
            raise
        Ninv = [[K.zero] * n for _ in range(n)]
    Sd = [[e * K.convert(delta) for e in r] for r in Ninv]
    hden = A.one
    for r in Sd:
        for e in r:
            hden = A.lcm(hden, K.denom(e))
    hexp = [mult_in(hden, p) for p in pis]
    h = pi_pow(pis, hexp)
    Sm = [[(MC.toA(e * K.convert(h)) if MC.is_poly(e * K.convert(h)) else A.zero) for e in r]
          for r in Sd]
    gexp = [max([0] + [-(-max(0, D.get(P.name, 0)) // P.e) for P in f.places]) for f in fibres]
    def linv(Psi):
        if Psi.shape[0] == Psi.shape[1] and Psi.det() != 0:
            return Psi.inv()
        if not lenient:
            raise AssertionError("Psi singular")
        return sp.zeros(Psi.shape[1], Psi.shape[0])
    Ls = [linv(psi_matrix(f, D, v)) for f in fibres]
    binf = [scal(Kpow_x(d[j]), v[j]) for j in range(n)]
    Linf = linv(psi_matrix(finf, D, binf, use_x=False))
    return dict(N=Nm, dexp=dexp, d=list(d), S=Sm, hexp=hexp, gexp=gexp, L=Ls, Linf=Linf, v=v)


# ------------------------------------------------------------------ the checker (mirror)
class Reject(Exception):
    pass


SKIP = set()   # mutation switch: checks named here are skipped (a weakened checker)


def need(cond, msg):
    if msg.split()[0] in SKIP:
        return
    if not cond:
        raise Reject(msg)


def ord_ge(P, u, bound):
    """ord_P(u) >= bound, from the known coefficients (the precision must reach bound)"""
    s = P.series(u)
    need(s.prec > bound, f"KP precision {s.prec} too low for bound {bound} at {P.name}")
    return all(P.F.is0(s.coeff(k)) for k in range(min(s.v, bound), bound))


def check(C, B, fibres, finf, D, cert):
    n = C.n
    pis = [f.pi for f in fibres]
    # K1: fibres
    for f in fibres + [finf]:
        need(sum(P.e * P.deg() for P in f.places) == n * f.degpi(), "K1 fibre sum")
    names = {P.name for f in fibres + [finf] for P in f.places}
    need(all(k in names for k in D), "K0 supp D outside the listed fibres")
    need(len({A.to_sympy(p) for p in pis}) == len(pis), "K0 Pi repeats a prime")
    N, dexp, d, S, hexp, gexp = (cert[k] for k in ("N", "dexp", "d", "S", "hexp", "gexp"))
    need(len(N) == n and all(len(r) == n for r in N) and len(d) == n, "K0 shapes")
    need(len(dexp) == len(pis) and len(hexp) == len(pis) and len(gexp) == len(pis), "K0 exps")
    need(all(k >= 0 for k in dexp + hexp + gexp), "K0 negative exponent")
    delta = pi_pow(pis, dexp)
    h = pi_pow(pis, hexp)
    # K3: v_j = delta^-1 sum_k N_kj B_k
    v = []
    for j in range(n):
        u = [K.zero] * n
        for k in range(n):
            u = vadd(u, scal(K.convert(N[k][j]), matcol(B, k)))
        v.append(scal(K.one / K.convert(delta), u))
    # K4: N S = h delta I; g covers D's positive part
    for i in range(n):
        for j in range(n):
            acc = sum((N[i][k] * S[k][j] for k in range(n)), A.zero)
            need(acc == (h * delta if i == j else A.zero), "K4 N S != h delta I")
    for f, gk in zip(fibres, gexp):
        need(all(gk * P.e >= D.get(P.name, 0) for P in f.places), "K4g g too small")
    # K2: membership
    for f in fibres:
        for P in f.places:
            for vj in v:
                need(ord_ge(P, vj, -D.get(P.name, 0)), f"K2 finite membership at {P.name}")
    binf = [scal(Kpow_x(d[j]), v[j]) for j in range(n)]
    for Q in finf.places:
        for bj in binf:
            need(ord_ge(Q, bj, -D.get(Q.name, 0)), f"K2inf infinite membership at {Q.name}")
    # K5, K6: left inverses
    for f, L in zip(fibres, cert["L"]):
        Psi = psi_matrix(f, D, v)
        need(L.shape[1] == Psi.shape[0] and L * Psi == sp.eye(Psi.shape[1]), f"K5 at {f.pi}")
    Psi = psi_matrix(finf, D, binf, use_x=False)
    need(cert["Linf"].shape[1] == Psi.shape[0] and cert["Linf"] * Psi == sp.eye(n), "K6")
    basis = [scal(Kpow_x(i), v[j]) for j in range(n) for i in range(d[j] + 1)]
    return basis, v
