"""ADR 0045 stage P (untrusted producer): curve data and ADR 0032 certificates for `w^n = T(x)`.

Given an ADR 0008 expression in the one-radicand class (`toXY e` = some p, route `g0`, radicand
a = P/Q in Q(x), w = Q*y, T = P*Q^(n-1)), compute everything `Risch.GCRoute.routeExpr6` needs:
  * the stored part `GCStored`: GI1's form num/den of the integrand (checked by `checkSrcGC`) and
    Eisenstein's witness pi, U, s, t, u, v (`checkDegGC`);
  * ADR 0032's `GCert`: G1's basis and maximality certificates (scripts/gc/maxcert.py, prod.py's
    local certificate at infinity), the support (fibre witnesses over every prime of T, of the
    integrand's denominator, and at infinity; places computed from T's factorization: over a prime
    pi of multiplicity k, g = gcd(n, k) residual factors of Z^g - U(alpha), ramification n/g), the
    cover witness, the derivative matrix, the Hermite witness (Trager's reduction on G1's basis), and
    the L(D_inf) certificate (scripts/gc/rr.py's Hess producer at the places over infinity).
The rest (left inverses of the band matrices, the nilpotency witness, the quotient series at
infinity, the linear system's solution or inconsistency vector, GI5a's residue witnesses) is filled
in by untrusted Lean producers (`PHelpers.lean`, copied into every generated file).

Usage (from anywhere; WT is the built worktree):
  ~/venvs/risch/bin/python -I prodP.py --expr '(1 + x^-2)^(1/3)/x^3' [-o Out.lean]
  ~/venvs/risch/bin/python -I prodP.py --entry '1.1.3.2:3077' [-o Out.lean]
  ~/venvs/risch/bin/python -I prodP.py --selftest
  ~/venvs/risch/bin/python -I prodP.py --reach [--jobs J]
Every Lean run: `cd WT && nice -n 19 lake env lean FILE` under a time and memory limit.
"""
import json
import math
import os
import re
import resource
import subprocess
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
WT = os.environ.get("WT", os.path.dirname(os.path.dirname(HERE)))   # the repo root (scripts/gc/..)
# generated Lean files go to scratch, never into the repo (CLAUDE.md rule 8)
SCRATCH = os.environ.get("GC_PROD_WORK", os.path.expanduser("~/scratch/prodP"))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(WT, "scripts"))
import maxcert as MC  # noqa: E402
import emit as EM  # noqa: E402
import rr  # noqa: E402
import prod as P29  # noqa: E402
import sympy as sp  # noqa: E402

x = MC.x
z = sp.Symbol("z")
Zs = sp.Symbol("Z")
A, K = MC.A, MC.K
QQ = sp.QQ


class Refuse(Exception):
    pass


# ------------------------------------------------------------------ polynomials over Q (sympy Poly)
def P(e):
    return sp.Poly(e, x, domain=QQ)


def monic_factors(T):
    """[(pi, k)] monic irreducible factors over Q, and the leading coefficient"""
    lc, fs = T.factor_list()
    out = []
    for f, k in fs:
        c = f.LC()
        out.append((f.monic(), k))
        lc = lc * c ** k
    return lc, out


def mult(p, pi):
    k = 0
    while not p.is_zero:
        q, r = p.div(pi)
        if not r.is_zero:
            break
        p, k = q, k + 1
    return k


def toK(p):
    return K.convert(A.from_sympy(p.as_expr()))


def KtoP(k):
    assert MC.is_poly(k), k
    return P(K.to_sympy(k))


def kden(k):
    return P(A.to_sympy(K.denom(k)))


def lp(p):
    """Lean literal of a polynomial (Poly, A or K element, sympy expr)"""
    if isinstance(p, sp.Poly):
        p = p.as_expr()
    return EM.lpoly(p)


def lq(q):
    return EM.lq(sp.Rational(q.numerator, q.denominator) if isinstance(q, Fr) else q)


def ll(xs):
    return "[" + ", ".join(xs) + "]"


def nfl(F, a):
    """Lean literal of a number-field element (tuple of Fractions, powers of z)"""
    cs = list(a)
    while cs and cs[-1] == 0:
        cs.pop()
    if not cs:
        return "(0 : PQ)"
    return "ofList [" + ", ".join(lq(c) for c in cs) + "]"


# ------------------------------------------------------------------ number fields Q(alpha)[Z]/phi
class Tower:
    """Q(alpha) = Q[a]/(pi) (pi monic irreducible), and E = Q(alpha)[Z]/(phi) (phi monic irreducible
    over Q(alpha)). Elements of E: lists (length dphi) of lists (length dpi) of Fractions."""

    def __init__(self, pi, phi):
        self.pi = [Fr(int(c.p), int(c.q)) for c in pi.all_coeffs()[::-1]]   # low to high, monic
        self.dp = len(self.pi) - 1
        self.phi = phi                       # low to high, each a dp-list; monic
        self.df = len(phi) - 1

    def amul(self, a, b):
        d = self.dp
        p = [Fr(0)] * (2 * d)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    p[i + j] += u * v
        for k in range(2 * d - 1, d - 1, -1):
            c = p[k]
            if c:
                p[k] = Fr(0)
                for i in range(d):
                    p[k - d + i] -= c * self.pi[i]
        return p[:d]

    def mul(self, a, b):
        d, dp = self.df, self.dp
        p = [[Fr(0)] * dp for _ in range(2 * d)]
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                w = self.amul(u, v)
                p[i + j] = [s + t for s, t in zip(p[i + j], w)]
        for k in range(2 * d - 1, d - 1, -1):
            c = p[k]
            if any(c):
                p[k] = [Fr(0)] * dp
                for i in range(d):
                    w = self.amul(c, self.phi[i])
                    p[k - d + i] = [s - t for s, t in zip(p[k - d + i], w)]
        return p[:d]

    def flat(self, a):
        return [c for u in a for c in u]

    def const(self, al):
        """an element of Q(alpha) (dp-list) as an element of E"""
        return [list(al)] + [[Fr(0)] * self.dp for _ in range(self.df - 1)]

    def gen_Z(self):
        e = [[Fr(0)] * self.dp for _ in range(self.df)]
        if self.df == 1:
            return [[-c for c in self.phi[0]]]
        e[1][0] = Fr(1)
        return e

    def gen_a(self):
        a = [Fr(0)] * self.dp
        if self.dp == 1:
            a[0] = -self.pi[0]
        else:
            a[1] = Fr(1)
        return self.const(a)


def solve_q(M, b):
    """M (list of columns, Fractions) c = b; None if inconsistent"""
    n, m = len(b), len(M)
    rows = [[M[j][i] for j in range(m)] + [b[i]] for i in range(n)]
    piv, r = [], 0
    for c in range(m):
        k = next((i for i in range(r, n) if rows[i][c] != 0), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        p = rows[r][c]
        rows[r] = [v / p for v in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b_ for a, b_ in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    if any(rows[i][m] != 0 for i in range(r, n)):
        return None
    sol = [Fr(0)] * m
    for i, c in enumerate(piv):
        sol[c] = rows[i][m]
    return sol


def primitive(tw):
    """(mu as low-to-high Fractions, alpha in Q(theta), Z in Q(theta)) with theta = Z + c*alpha a
    primitive element of E over Q; mu = z (theta = 0) when E = Q."""
    D = tw.dp * tw.df
    a_e, Z_e = tw.gen_a(), tw.gen_Z()
    if D == 1:
        return [Fr(0), Fr(1)], (tw.flat(a_e)[0],), (tw.flat(Z_e)[0],)
    for c in ([0] if tw.dp == 1 else []) + list(range(1, 30)) + list(range(-1, -30, -1)):
        if tw.df == 1:
            th = a_e                                  # theta = alpha
        else:
            th = [[s + c * t for s, t in zip(u, v)] for u, v in zip(Z_e, a_e)]
        pw = [tw.const([Fr(1)] + [Fr(0)] * (tw.dp - 1))]
        for _ in range(D):
            pw.append(tw.mul(pw[-1], th))
        cols = [tw.flat(p) for p in pw[:D]]
        sol = solve_q(cols, [-v for v in tw.flat(pw[D])])
        if sol is None:
            continue
        # check independence: the first D powers span (solve for alpha and Z)
        sa = solve_q(cols, tw.flat(a_e))
        sz = solve_q(cols, tw.flat(Z_e))
        if sa is None or sz is None:
            continue
        mu = sol + [Fr(1)]
        if not sp.Poly([sp.Rational(v.numerator, v.denominator) for v in mu[::-1]], z).is_irreducible:
            continue
        return mu, tuple(sa), tuple(sz)
    raise Refuse("no primitive element")


# ------------------------------------------------------------------ places of w^n = T over pi
class PlaceData:
    pass


def nf_pow(F, a, k):
    r = F.one()
    for _ in range(k):
        r = F.mul(r, a)
    return r


def nf_poly_at(F, p, a):
    """p (Poly over Q) at a in F"""
    acc = F.zero()
    for c in p.all_coeffs():
        acc = F.add(F.mul(acc, a), F.ofq(Fr(int(c.p), int(c.q))))
    return acc


def series_root(F, n, Bs, N):
    """R = B^(1/n), B[0] = 1, first N coefficients (r_m = sum_j (j - n(m-j)) b_j r_(m-j) / (n m))"""
    R = [F.one()]
    for m in range(1, N):
        acc = F.zero()
        for j in range(1, min(m, len(Bs) - 1) + 1):
            if not F.is0(Bs[j]):
                acc = F.add(acc, F.mul(F.ofq(Fr(j - n * (m - j))), F.mul(Bs[j], R[m - j])))
        R.append(F.mul(F.ofq(Fr(1, n * m)), acc))
    return R


def places_over(n, T, pi, N):
    """the places of w^n = T(x) over the monic irreducible pi, with N-term y-expansions"""
    k = mult(T, pi)
    g = math.gcd(n, k) if k else n
    e, kp = n // g, k // g
    U = T.quo(pi ** k)
    dpi = pi.degree()
    # U(alpha) in Q(alpha) = Q[a]/(pi)
    Kal = QQ.algebraic_field(sp.CRootOf(pi.as_expr(), 0)) if dpi > 1 else QQ
    if dpi > 1:
        gen = Kal.from_sympy(sp.CRootOf(pi.as_expr(), 0))
        Ua = Kal.zero
        for c in U.all_coeffs():
            Ua = Ua * gen + Kal.from_sympy(c)
        res = sp.Poly(Zs ** g - Kal.to_sympy(Ua), Zs, domain=Kal)
    else:
        a0 = -pi.all_coeffs()[-1]
        res = sp.Poly(Zs ** g - U.eval(a0), Zs, domain=QQ)
    _, facs = res.factor_list()
    out = []
    for phi, m_ in facs:
        assert m_ == 1
        phi = phi.monic()
        cs = phi.rep.to_list()[::-1] if dpi > 1 else phi.all_coeffs()[::-1]
        if dpi > 1:
            coeffs = []
            for c in cs:
                l = [Fr(int(v.numerator), int(v.denominator)) for v in c.to_list()[::-1]]
                coeffs.append((l + [Fr(0)] * dpi)[:dpi])
        else:
            coeffs = [[Fr(int(sp.Rational(c).p), int(sp.Rational(c).q))] for c in cs]
        tw = Tower(pi, coeffs)
        mu, al, Zv = primitive(tw)
        F = rr.NF(sum(sp.Rational(c.numerator, c.denominator) * z ** i for i, c in enumerate(mu)))
        pl = PlaceData()
        pl.k, pl.g, pl.e, pl.kp, pl.pi, pl.F, pl.mu = k, g, e, kp, pi, F, mu
        pl.alpha, pl.vbar, pl.phi = al, Zv, coeffs
        pl.theta_c = None
        # theta in terms of alpha and vbar: recover c with theta = vbar + c*alpha (or alpha / 0)
        D = tw.dp * tw.df
        if D == 1:
            pl.theta = ("zero",)
        elif tw.df == 1:
            pl.theta = ("alpha",)
        else:
            th = F.of(z)
            cs_ = [c for c in [0] + list(range(1, 30)) + list(range(-1, -30, -1))
                   if F.sub(th, F.add(Zv, F.mul(F.ofq(c), al))) == F.zero()]
            assert cs_, "theta"
            pl.theta = ("v", cs_[0])
        dpa = nf_poly_at(F, pi.diff(x), al)
        assert not F.is0(dpa)
        if e == 1:
            c = F.one()
            L = F.mul(nf_pow(F, dpa, kp), Zv)
        else:
            r = next(r for r in range(e) if (r * kp + 1) % e == 0)
            q = (r * kp + 1) // e
            c = F.mul(nf_pow(F, Zv, r), F.inv(dpa))
            L = nf_pow(F, Zv, q)
        # T(alpha + c t^e) as a polynomial in t over F
        xt = [al] + [F.zero()] * (e - 1) + [c]
        Tt = [F.zero()]
        for co in T.all_coeffs():
            prod_ = [F.zero()] * (len(Tt) + e)
            for i, u in enumerate(Tt):
                for j, v in enumerate(xt):
                    prod_[i + j] = F.add(prod_[i + j], F.mul(u, v))
            prod_[0] = F.add(prod_[0], F.ofq(Fr(int(co.p), int(co.q))))
            Tt = prod_
        assert all(F.is0(Tt[i]) for i in range(n * kp)), "order of T at the place"
        At = Tt[n * kp:]
        Ln = nf_pow(F, L, n)
        assert At[0] == Ln, "leading coefficient"
        Lni = F.inv(Ln)
        Bs = [F.mul(a, Lni) for a in At]
        R = series_root(F, n, Bs, N + 2)
        ws = [F.zero()] * kp + [F.mul(L, r_) for r_ in R]
        pl.c, pl.cinv, pl.L = c, F.inv(c), L
        pl.ys = ws[:N]
        pl.z0 = ws[N]
        pl.M = N + (n - 1) * kp
        pl.dinv = F.inv(F.mul(F.ofq(n), nf_pow(F, L, n - 1)))
        pl.wser = ws
        out.append(pl)
    return out


# ------------------------------------------------------------------ the function field Q(x)[w]/(w^n - T)
def kvec(n, i, c=None):
    v = [K.zero] * n
    v[i] = K.one if c is None else c
    return v


def ff_inv(Cc, u):
    M = Cc.mulmat(u)
    Mi = MC.kmat_inv(M)
    return [Mi[i][0] for i in range(Cc.n)]


def ff_pow(Cc, u, k):
    r = kvec(Cc.n, 0)
    for _ in range(abs(k)):
        r = Cc.mul(r, u)
    return ff_inv(Cc, r) if k < 0 else r


def eval_tree(j, Cc, Q, a):
    """the sugar tree's value in Q(x)[w]/(w^n - T), with every radical a^c read as y^(n c), y = w/Q"""
    n = Cc.n
    if isinstance(j, str) and j == "x":
        return kvec(n, 0, K.convert(A.from_sympy(x)))
    if isinstance(j, (str, int, float)):
        q = sp.Rational(str(j))
        return kvec(n, 0, K.convert(q))
    op, args = j[0], j[1:]
    ev = [eval_tree(t, Cc, Q, a) for t in args] if op not in ("^", "sqrt") else None
    if op == "+":
        acc = ev[0]
        for v in ev[1:]:
            acc = [p + q for p, q in zip(acc, v)]
        return acc
    if op == "*":
        acc = ev[0]
        for v in ev[1:]:
            acc = Cc.mul(acc, v)
        return acc
    if op == "-" and len(args) == 2:
        return [p - q for p, q in zip(ev[0], ev[1])]
    if op == "/" and len(args) == 2:
        return Cc.mul(ev[0], ff_inv(Cc, ev[1]))
    if op == "neg":
        return [-p for p in ev[0]]
    if op == "inv":
        return ff_inv(Cc, ev[0])
    if op in ("sqrt", "^"):
        base = args[0]
        c = sp.Rational(1, 2) if op == "sqrt" else (sp.Rational(str(args[1])) if isinstance(args[1], (str, int)) else None)
        if c is None:
            raise Refuse("non-numeric exponent")
        if c.q == 1:
            return ff_pow(Cc, eval_tree(base, Cc, Q, a), int(c))
        bv = eval_tree(base, Cc, Q, a)
        if any(b != K.zero for b in bv[1:]) or bv[0] != a:
            raise Refuse("a radical whose base is not the radicand")
        m = c * n
        if m.q != 1:
            raise Refuse("exponent not a multiple of 1/n")
        y = [e / Q for e in kvec(n, 1)]
        return ff_pow(Cc, y, int(m))
    raise Refuse(f"operation {op} (exp/log or a function) in the integrand")


# ------------------------------------------------------------------ the derivative matrix and Hermite
def kdiff(k):
    num, den = K.numer(k), K.denom(k)
    return (K.convert(num.diff(0)) * K.convert(den) - K.convert(num) * K.convert(den.diff(0))) / K.convert(den ** 2)


def wmatrix(Cc, T, B, Binv):
    """W[i][j]: b_i' = sum_j W_ij b_j"""
    n = Cc.n
    Tk = K.convert(A.from_sympy(T.as_expr()))
    lw = K.convert(A.from_sympy(T.diff(x).as_expr())) / (K.convert(n) * Tk)
    W = []
    for i in range(n):
        b = MC.col(B, i)
        d = [kdiff(b[l]) + b[l] * K.convert(l) * lw for l in range(n)]
        W.append(MC.coords(B, Binv, d))
    return W


def hermite(n, W, Ac, D):
    """Trager's Hermite reduction on an integral basis: g = sum Ac_j b_j / D = h' + r, r.d squarefree.
    Ac: K coordinates (polynomial), D: Poly. Returns (h coords K, r coords K)."""
    g = [a / toK(D) for a in Ac]
    h = [K.zero] * n
    for _ in range(64):
        den = P(1)
        for c in g:
            den = den.lcm(kden(c))
        _, sq = den.sqf_list()
        m = max([i for _, i in sq] + [1])
        if m <= 1:
            return h, g
        V = next(f for f, i in sq if i == m).monic()
        Dn = den.monic()
        U = Dn.quo(V ** m)
        Vk = toK(V)
        Am = [KtoP(c * toK(Dn)) for c in g]

        def modV(k):
            num, dd = P(A.to_sympy(K.numer(k))), P(A.to_sympy(K.denom(k)))
            s_, t_, gg = dd.gcdex(V)
            if gg.degree() != 0:
                raise Refuse("Hermite: a denominator not coprime to V")
            return (num * s_ * (1 / gg.LC())).rem(V)
        Vp = V.diff(x)
        Mt = [[(P(-(m - 1)) * U * Vp if i == j else P(0)) + (U * modV(Vk * W[i][j])) for j in range(n)]
              for i in range(n)]
        Ms = sp.Matrix(n, n, lambda i, j: Mt[i][j].rem(V).as_expr())
        det = P(Ms.det(method="berkowitz")).rem(V)
        s_, _, gg = det.gcdex(V)
        if gg.degree() != 0 or det.is_zero:
            raise Refuse("Hermite: singular system mod V")
        dinv = (s_ * (1 / gg.LC())).rem(V)
        adj = Ms.adjugate(method="berkowitz")
        # row vector Bv with Bv * Mt = A (mod V): Bv = A * adj / det
        Bv = []
        for i in range(n):
            acc = P(0)
            for j in range(n):
                acc += Am[j].rem(V) * P(adj[j, i]).rem(V)
            Bv.append((acc * dinv).rem(V))
        hs = [toK(b) / toK(V) ** (m - 1) for b in Bv]
        dh = [kdiff(hs[j]) + sum((hs[i] * W[i][j] for i in range(n)), K.zero) for j in range(n)]
        g = [g[j] - dh[j] for j in range(n)]
        h = [h[j] + hs[j] for j in range(n)]
        den2 = P(1)
        for c in g:
            den2 = den2.lcm(kden(c))
        if mult(den2, V) >= m or any(mult(den2, f) > i for f, i in sq if i < m and i > 1):
            raise Refuse("Hermite: no progress at V")
    raise Refuse("Hermite: no convergence")


def belt(coords):
    """(c, d) polynomial numerators over a monic common denominator"""
    den = P(1)
    for c in coords:
        den = den.lcm(kden(c))
    den = den.monic()
    return [KtoP(c * toK(den)) for c in coords], den


# ------------------------------------------------------------------ elements at a place
def coords_at(Cc, B, Binv, v, pi, local, resgen=False):
    """polynomial coordinates over B of v (K-vector in powers of w); for a local basis (maximal at pi
    only) denominators coprime to pi are cleared (a unit at the places over pi; for a residue
    generator rescaled by its value, so the residue is unchanged; pi = x there, so the value is a
    rational number)"""
    cs = MC.coords(B, Binv, v)
    den = P(1)
    for c in cs:
        den = den.lcm(kden(c))
    if den.degree() > 0:
        if not local or not den.gcd(pi).degree() == 0:
            raise Refuse("coordinates not polynomial at a global basis")
        sc = toK(den)
        if resgen:
            sc = sc / K.convert(den.eval(0))
        cs = [c * sc for c in cs]
    return [KtoP(c) for c in cs]


def place_elems(Cc, B, Binv, pl, local):
    """unif, resgen coordinates and the residual factor's element phi(v) (for separation)"""
    n, pi, e, kp = Cc.n, pl.pi, pl.e, pl.kp
    piK = toK(pi)
    w = kvec(n, 1) if n > 1 else None

    def wpow(b):
        return ff_pow(Cc, w, b)
    if e == 1:
        un = kvec(n, 0, piK)
    else:
        b = next(b for b in range(e) if (b * kp) % e == 1 % e)
        a = (1 - b * kp) // e
        un = [c * piK ** a for c in wpow(b)]
    v = [c / piK ** kp for c in wpow(e)] if e < n else kvec(n, 0, toK(Cc_T(Cc).quo(pi ** pl.k)))
    F = pl.F
    if pl.theta[0] == "zero":
        rg = [K.zero] * n
    elif pl.theta[0] == "alpha":
        rg = kvec(n, 0, K.convert(A.from_sympy(x)))
    else:
        c = pl.theta[1]
        rg = [vv + (K.convert(A.from_sympy(c * x)) if i == 0 else K.zero) for i, vv in enumerate(v)]
    # phi(v) with phi's coefficients (in Q(alpha)) lifted to Q[x]
    ph = kvec(n, 0, K.zero)
    vp = kvec(n, 0)
    for co in pl.phi:
        cK = K.convert(A.from_sympy(sum(sp.Rational(q.numerator, q.denominator) * x ** i for i, q in enumerate(co))))
        ph = [p_ + cK * q_ for p_, q_ in zip(ph, vp)]
        vp = Cc.mul(vp, v)
    return (coords_at(Cc, B, Binv, un, pi, local), coords_at(Cc, B, Binv, rg, pi, local, resgen=True),
            coords_at(Cc, B, Binv, ph, pi, local))


def Cc_T(Cc):
    return P(-K.to_sympy(Cc.a[0]))


IRR = {}
ZC = None


def rabin(g, var, n):
    """Rabin's certificate (emit.py's irr_cert) for a monic g with rational coefficients, reduced
    mod q as Lean's `redQ` does; Frobenius powers by repeated squaring mod g"""
    from sympy.polys.galoistools import gf_pow_mod, gf_sub, gf_rem, gf_gcdex, gf_irreducible_p
    from sympy import ZZ
    cs = [sp.Rational(c) for c in sp.Poly(g, var).all_coeffs()]
    for q in sp.primerange(3, 400):
        if any(c.q % q == 0 for c in cs):
            continue
        gq = [ZZ(int(c.p * pow(int(c.q), -1, q)) % q) for c in cs]
        if gq[0] % q == 0 or not gf_irreducible_p(gq, q, ZZ):
            continue
        wit = []
        for r in sorted(set(sp.primefactors(n))):
            xq = gf_pow_mod([ZZ(1), ZZ(0)], q ** (n // r), gq, q, ZZ)
            h = gf_sub(xq, gf_rem([ZZ(1), ZZ(0)], gq, q, ZZ), q, ZZ)
            s_, t_, d_ = gf_gcdex(h, gq, q, ZZ)
            assert d_ == [1], (g, q, r)
            wit.append(([int(c) % q for c in s_[::-1]] or [0], [int(c) % q for c in t_[::-1]] or [0]))
        return q, wit
    raise RuntimeError("no q")


def curve_irr(fexpr, n):
    """emit.py's curve_irr with `rabin` (rational coefficients): f(a, y) irreducible, certified"""
    yv = sp.Symbol("y")
    for a in list(range(0, 12)) + list(range(-1, -12, -1)):
        g = sp.Poly(sp.expand(fexpr.subs(x, a)), yv)
        if g.degree() != n or not g.is_irreducible:
            continue
        try:
            q, wit = rabin(g.as_expr(), yv, n)
            return a, q, wit
        except RuntimeError:
            continue
    raise Refuse("no specialization f(a, y) with a Rabin certificate (G1's checkIrr)")


def irr_lean(poly, var):
    """(IrrCert, Option ZCert): Rabin's certificate (ADR 0025), else ADR 0033's ZCert
    (`scripts/gc/zcert.py`, untrusted) with a dummy Rabin certificate"""
    global ZC
    key = (str(poly), str(var))
    if key not in IRR:
        d = sp.Poly(poly, var).degree()
        if d <= 1:
            IRR[key] = ("⟨2, []⟩", "none")
        else:
            try:
                q, wit = rabin(poly, var, d)
                IRR[key] = (EM.irr_lean(q, wit), "none")
            except RuntimeError:
                if ZC is None:
                    import zcert as ZC_
                    ZC = ZC_
                cs = [Fr(int(c.p), int(c.q)) for c in sp.Poly(poly, var).all_coeffs()[::-1]]
                c = ZC.produce(cs)
                IRR[key] = ("⟨2, []⟩", "some " + ZC.lean_cert(c))
    return IRR[key]


def placeW_lean(pl, un, rg):
    F = pl.F
    mu_expr = F.mu_expr
    pirr, piz = irr_lean(pl.pi.as_expr(), x)
    mirr, muz = irr_lean(mu_expr, z)
    fields = [pirr, nfl(F, pl.mu), mirr, nfl(F, pl.alpha), str(pl.e),
              nfl(F, pl.c), nfl(F, pl.cinv), ll([nfl(F, y_) for y_ in pl.ys]), str(pl.M), nfl(F, pl.z0),
              nfl(F, pl.dinv), ll([lp(u) for u in un]), ll([lp(u) for u in rg]), piz, muz]
    names = ["πIrr", "μ", "μIrr", "α", "e", "c", "cinv", "ys", "M", "z0", "dinv", "unif", "resgen", "πZ", "μZ"]
    return "{ " + ", ".join(f"{k} := {v}" for k, v in zip(names, fields)) + " }"


def fibreW_lean(Cc, B, Binv, pi, pls, local):
    pws, phis = [], []
    for pl in pls:
        un, rg, ph = place_elems(Cc, B, Binv, pl, local)
        pws.append(placeW_lean(pl, un, rg))
        phis.append(ph)
    seps = [ll([lp(u) for u in phis[i]]) for i, j in combinations(range(len(pls)), 2)]
    return f"⟨{lp(pi)}, {ll(pws)}, {ll(seps)}⟩"


# ------------------------------------------------------------------ places over infinity for rr.py
class InfPlace(rr.Place):
    """an rr place of F (x = 1/(c s^e), y = w_inf(s)/(c s^e)^E) from a place of C.atInf over t"""

    def __init__(self, Cc, pl, E, name, prec):
        F = pl.F
        self.C, self.F, self.e, self.name, self.prec, self.infinite = Cc, F, pl.e, name, prec, True
        self.alpha, self.c, self.m = pl.alpha, pl.c, None
        ts = rr.LS(F, 0, [F.zero()] * pl.e + [pl.c] + [F.zero()] * (prec + 60))
        self.xs = ts.inv()
        tE = rr.LS(F, 0, [F.one()] + [F.zero()] * (prec + 60))
        for _ in range(E):
            tE = tE.mul(ts)
        self.ys = rr.LS(F, 0, pl.wser).mul(tE.inv())


def ord_inf(Pl, Bcols, coords, d):
    """order at an rr place of sum coords_j b_j / d"""
    n = len(coords)
    v = [K.zero] * n
    for j in range(n):
        for i in range(n):
            v[i] += toK(coords[j]) * Bcols[j][i]
    v = [c / toK(d) for c in v]
    return Pl.series(v).order()


# ------------------------------------------------------------------ the producer
HMAX = 100


def iroot(a, n):
    if a < 0:
        if n % 2 == 0:
            return None
        r = iroot(-a, n)
        return -r if r is not None else None
    r = int(round(a ** (1.0 / n))) if a < 2 ** 1000 else int(sp.integer_nthroot(a, n)[0])
    for c in (r - 1, r, r + 1):
        if c >= 0 and c ** n == a:
            return c
    r, ex = sp.integer_nthroot(a, n)
    return int(r) if ex else None


def rational_point(T, n, primes):
    """a = p/q (height <= HMAX) off the listed primes with T(a) a nonzero rational n-th power"""
    cs = [Fr(int(c.p), int(c.q)) for c in T.all_coeffs()]
    for h in range(0, HMAX + 1):
        for q in range(1, h + 1) if h else [1]:
            for p in sorted({h, -h} if q < h else set(range(-h, h + 1)), key=abs):
                if math.gcd(p, q) != 1 or (h == 0 and p != 0):
                    continue
                a = Fr(p, q)
                v = Fr(0)
                for c in cs:
                    v = v * a + c
                if v == 0 or any(pr.eval(sp.Rational(p, q)) == 0 for pr in primes):
                    continue
                if iroot(v.numerator, n) is not None and iroot(v.denominator, n) is not None:
                    return sp.Rational(p, q)
    return None


def padl(xs, n, z_="(0 : PQ)"):
    return xs + [z_] * (n - len(xs))


def produce(tag, n, anum, aden, tree, Nmin=24, prec_inf=40, extra_primes=(), g_vec=None, inf_pad=0):
    """Lean text: `St_tag : GCStored` and `Ce_tag : GCert` (before the Lean-side finishing).
    For GI5b's remainder (prod5b.py): `extra_primes` are listed as fibres too, `g_vec` (a K-vector in
    powers of w) replaces the integrand in the certificate's `g`, Hermite and L(D_inf) parts (the
    stored part stays the integrand's), and the expansions at infinity are lengthened for a D_inf of
    at least `inf_pad` (so two calls with the same arguments give the same support)."""
    meta = {"n": n}
    anum, aden = P(anum), P(aden)
    T = anum * aden ** (n - 1)
    meta["T"] = str(T.as_expr())
    # Eisenstein's witness
    lc, facs = monic_factors(T)
    simple = [f for f, k in facs if k == 1]
    if not simple:
        raise Refuse("T3: T has no simple root")
    pie = P(1)
    for f in simple:
        pie *= f
    Ue = T.quo(pie)
    s1, t1, h1 = pie.gcdex(pie.diff(x))
    u1, v1, h2 = pie.gcdex(Ue)
    assert h1 == P(1) and h2 == P(1)
    # the curve and the integrand
    yv = sp.Symbol("y")
    fexpr = yv ** n - T.as_expr()
    Cc = MC.Curve(fexpr, tag)
    Qk, ak = toK(aden), toK(anum) / toK(aden)
    g = eval_tree(tree, Cc, Qk, ak)
    gnum, gden = belt(g)
    if g_vec is not None:
        g = g_vec
    st = f"⟨{ll(padl([lp(c) for c in gnum], n))}, {lp(gden)}, {lp(pie)}, {lp(Ue)}, {lp(s1)}, {lp(t1)}, {lp(u1)}, {lp(v1)}⟩"
    # G1: basis and maximality (finite), local basis at infinity
    B, data, _ = MC.integral_basis(Cc)
    cert = MC.certificate(Cc, B, data)
    # maxcert.py drops a Smith pair when g_i is a non-monic associate of the gcd; prod.py's fix
    cert["albe"] = [P29.bezout_pair(cert["p"], cert["D"][i][i], cert["gs"][i]) for i in range(n)]
    if MC.check(Cc, cert):
        raise Refuse(f"maxcert's mirror check fails: {MC.check(Cc, cert)[:2]}")
    Binv = MC.kmat_inv(B)
    E = -(-T.degree() // n)
    Tinf = P(sp.expand(x ** (n * E) * T.as_expr().subs(x, 1 / x)))
    Ci = MC.Curve(yv ** n - Tinf.as_expr(), tag + "Inf")
    Bi = P29.local_basis(Ci, x)
    Biinv = MC.kmat_inv(Bi)
    ia, iq, iwit = curve_irr(fexpr, n)
    # basis denominators (for the expansions' precision)
    prodden = P(1)
    for j in range(n):
        dj = P(1)
        for c in MC.col(B, j):
            dj = dj.lcm(kden(c))
        prodden *= dj
    # fibres: the primes of T and of the integrand's denominator, and a rational fibre if needed
    primes = [f for f, _ in facs]
    for f, _ in monic_factors(gden)[1] if gden.degree() > 0 else []:
        if f not in primes:
            primes.append(f)
    for f in extra_primes:
        if f not in primes:
            primes.append(f)
    fibs = []
    for pi in primes:
        pls = places_over(n, T, pi, 1)
        eP = max(pl.e for pl in pls)
        N = max(Nmin, eP * mult(prodden, pi) + 2 * eP + 8)
        fibs.append((pi, places_over(n, T, pi, N)))
    kinf = mult(Tinf, P(x))
    infp = places_over(n, Tinf, P(x), Nmin + 8 * n)
    Aplace = None
    for j, pl in enumerate(infp):
        if len(pl.mu) == 2:
            Aplace = ("true", 0, j)
            break
    if Aplace is None:
        for i, (pi, pls) in enumerate(fibs):
            for j, pl in enumerate(pls):
                if len(pl.mu) == 2:
                    Aplace = ("false", i, j)
                    break
            if Aplace:
                break
    if Aplace is None:   # a fibre over x - a with T(a) a nonzero rational n-th power
        a0 = rational_point(T, n, primes)
        if a0 is not None:
            pi = P(x - a0)
            pls = places_over(n, T, pi, Nmin)
            j = next(j for j, pl in enumerate(pls) if len(pl.mu) == 2)
            fibs.append((pi, pls))
            Aplace = ("false", len(fibs) - 1, j)
    eis_field = ""
    if Aplace is None:
        # ADR 0032 amendment B: no rational place found, so certify absolute irreducibility by the
        # Eisenstein witness instead (f = w^n - T: a_0 = -T = pi * (-Ue), a_i = 0 for 0 < i < n), and
        # put A at a listed place of minimal residue degree (checkCurveG still checks its index)
        cands = [((len(pl.mu) - 1), ("true", 0, j)) for j, pl in enumerate(infp)] + \
                [((len(pl.mu) - 1), ("false", i, j)) for i, (_, pls) in enumerate(fibs) for j, pl in enumerate(pls)]
        if not cands:
            raise Refuse("no listed place (amendment B needs one for the index A)")
        meta["A_degree"], Aplace = min(cands, key=lambda c: c[0])
        meta["eis"] = True
        eis_field = (f", eis := ⟨{lp(pie)}, {lp(-Ue)}, {ll(['0'] * n)}, {lp(s1)}, {lp(t1)}, {lp(u1)}, "
                     f"{lp(-v1)}⟩")
    meta["places"] = {"fin": [[str(pi.as_expr()), [(pl.e, len(pl.mu) - 1) for pl in pls]] for pi, pls in fibs],
                      "inf": [(pl.e, len(pl.mu) - 1) for pl in infp]}
    fws = [fibreW_lean(Cc, B, Binv, pi, pls, False) for pi, pls in fibs]
    fwi = fibreW_lean(Ci, Bi, Biinv, P(x), infp, True)
    cov_ex = [mult(T, pi) for pi, _ in fibs]
    cov = f"⟨{ll([str(k) for k in cov_ex])}, [pC ({lq(Fr(-1) / Fr(int(sp.Rational(lc).p), int(sp.Rational(lc).q)))})], [0, pC ({lq(Fr(1) / (n * Fr(int(sp.Rational(lc).p), int(sp.Rational(lc).q))))})]⟩"
    # the derivative matrix
    W = wmatrix(Cc, T, B, Binv)
    Ed = P(1)
    for row in W:
        for c in row:
            Ed = Ed.lcm(kden(c))
    Ed = Ed.monic()
    Mw = [[KtoP(c * toK(Ed)) for c in row] for row in W]
    dw = f"⟨{lp(Ed)}, {ll([ll([lp(c) for c in row]) for row in Mw])}⟩"
    # the integrand over B, Hermite
    gB = MC.coords(B, Binv, g)
    gc, gd = belt(gB)
    hK, rK = hermite(n, W, [toK(c) for c in gc], gd)
    hc, hd = belt(hK)
    rc, rd = belt(rK)
    if rd.degree() == 0:
        rs, rt = P(1) * (1 / rd.LC()), P(0)
    else:
        rs, rt, hh = rd.gcdex(rd.diff(x))
        assert hh == P(1)
    meta["hermite"] = {"h_d": str(hd.as_expr()), "r_d": str(rd.as_expr()), "r_zero": all(c.is_zero for c in rc)}
    # D_inf and the L(D_inf) certificate (Hess, rr.py) at the places over infinity
    Bcols = [MC.col(B, j) for j in range(n)]
    rrinf = [InfPlace(Cc, pl, E, f"inf{j}", prec_inf) for j, pl in enumerate(infp)]
    if all(c.is_zero for c in rc):
        Dinf = [0] * len(infp)
    else:
        Dinf = []
        for Pl in rrinf:
            o = ord_inf(Pl, Bcols, rc, rd)
            if o is None:
                raise Refuse("order of the remainder at infinity not determined")
            Dinf.append(max(0, Pl.e - o))
    pad = max(Dinf + [inf_pad])
    if pad > 0:   # longer expansions at infinity for the poles of r and of L(D_inf)
        infp = places_over(n, Tinf, P(x), Nmin + 8 * n + 3 * pad)
        fwi = fibreW_lean(Ci, Bi, Biinv, P(x), infp, True)
        rrinf = [InfPlace(Cc, pl, E, f"inf{j}", prec_inf) for j, pl in enumerate(infp)]
    meta["Dinf"] = Dinf
    D = {Pl.name: m for Pl, m in zip(rrinf, Dinf) if m}
    lcr = rr.produce(Cc, B, [], rr.Fibre(None, rrinf), D)
    nf = len(fibs)
    zeros = ll(["0"] * nf)
    Nl = ll([ll([lp(A.to_sympy(lcr["N"][k][j])) for j in range(n)]) for k in range(n)])
    Sl = ll([ll([lp(A.to_sympy(lcr["S"][k][j])) for j in range(n)]) for k in range(n)])
    lcl = (f"{{ N := {Nl}, d := {ll([f'({v} : ℤ)' for v in lcr['d']])}, S := {Sl}, dexp := {zeros}, "
           f"hexp := {zeros}, gexp := {zeros}, L := [], Linf := [] }}")
    meta["d"] = list(lcr["d"])
    belt_l = lambda cs, d: f"⟨{ll([lp(c) for c in cs])}, {lp(d)}⟩"  # noqa: E731
    ce = (f"{{ a := {EM.lq(ia)}, irr := {EM.irr_lean(iq, iwit)}, B := {EM.basis_lean(Cc, B)}, "
          f"mc := {EM.maxcert_lean(Cc, B, cert)}, Bi := {EM.basis_lean(Ci, Bi)}, mci := {P29.local_cert(Ci, Bi, x)}, "
          f"s := ⟨{ll(fws)}, {fwi}⟩, A := ({Aplace[0]}, {Aplace[1]}, {Aplace[2]}), cov := {cov}, dw := {dw}, "
          f"g := {belt_l(gc, gd)}, hw := ⟨{belt_l(hc, hd)}, {belt_l(rc, rd)}, {lp(rs)}, {lp(rt)}⟩, k := 1, "
          f"Q := [], qs := [], lc := {lcl}, lin := .sol []{eis_field} }}")
    text = f"def St_{tag} : GCStored := {st}\n\ndef Ce_{tag} : GCert := {ce}\n"
    return text, meta


# ------------------------------------------------------------------ expressions, Lean files
def tree_of(sympy_text):
    import make_expcorpus as mk
    return mk.sugar_tree(sp.sympify(sympy_text, locals={"x": mk.x}, evaluate=False))


def lean_sugar(tree):
    import run_g0x_corpus as G
    return G.sugar(tree)


def radicand(tree):
    """(n, base tree) of the radicals (one base syntactically), or a Refuse"""
    rads = []

    def walk(j):
        if isinstance(j, list):
            op = j[0]
            if op == "sqrt":
                rads.append((sp.Rational(1, 2), j[1]))
            elif op == "^" and isinstance(j[2], (str, int)):
                c = sp.Rational(str(j[2]))
                if c.q != 1:
                    rads.append((c, j[1]))
            for t in j[1:]:
                walk(t)
    walk(tree)
    if not rads:
        raise Refuse("no radical")
    bases = {json.dumps(b) for _, b in rads}
    if len(bases) > 1:
        raise Refuse("several radicands")
    n = 1
    for c, _ in rads:
        n = n * c.q // math.gcd(n, c.q)
    return n, rads[0][1]


def problem(tree):
    """(n, anum, aden) as toXY computes them (a reduced, aden monic)"""
    n, base = radicand(tree)
    one = MC.Curve(sp.Symbol("y") ** 2 - 1, "one")       # any curve: the base has no radical
    v = eval_tree(base, one, None, None)
    if v[1] != K.zero:
        raise Refuse("nested radical")
    a = v[0]
    num, den = P(A.to_sympy(K.numer(a))), P(A.to_sympy(K.denom(a)))
    c = den.LC()
    return n, num * (1 / c), den * (1 / c)


def lean_header():
    return open(os.path.join(HERE, "PHelpers.lean")).read().replace("\nend StageP\n", "\n")


def entry_lean(tag, sympy_text, Nmin=24):
    """(Lean lines for one entry, meta); the #eval prints `tag<TAB>answer...`"""
    tree = tree_of(sympy_text)
    n, an, ad = problem(tree)
    text, meta = produce(tag, n, an, ad, tree, Nmin=Nmin)
    ev = f'#eval IO.println (run6 "{tag}" {lean_sugar(tree)} St_{tag} Ce_{tag})'
    return text + "\n" + ev + "\n", meta


def run_lean(path, secs=900, mem_mb=6144):
    """`lake env lean` at nice 19 under scripts/proclimit.py's wrapper (time limit, session RSS
    limit; usable from threads); (rc, output, secs, peak MB of the session)"""
    def lim():   # the producer's soft address-space limit is not inherited (oleans are mapped)
        resource.setrlimit(resource.RLIMIT_AS, (resource.getrlimit(resource.RLIMIT_AS)[1],) * 2)
    t0 = time.time()
    p = subprocess.run([sys.executable, "-I", os.path.join(WT, "scripts", "proclimit.py"), "--secs", str(secs),
                        "--rss-mb", str(mem_mb), "--", "nice", "-n", "19", "lake", "env", "lean", path],
                       cwd=WT, capture_output=True, text=True, preexec_fn=lim)
    m = re.search(r"proclimit: status=(\S+) rc=(\S+) secs=\S+ peak_rss_mb=(\S+)", p.stderr)
    st, peak = (m.group(1), float(m.group(3))) if m else ("?", -1)
    err = "\n".join(l for l in (p.stdout + p.stderr).splitlines()
                    if "error" in l.lower() or (st != "ok" and "proclimit" in l))
    return (p.returncode if st == "ok" else 124), p.stdout + ("\n" + err if err else ""), time.time() - t0, peak


# ------------------------------------------------------------------ the corpus (reach)
ROWS = os.path.join(WT, "corpus", "gc_route_entries.json")   # the reach triage's genus >= 1 rows
WORK = os.path.join(SCRATCH, "reach")


def load_rows():
    out = []
    for r in json.load(open(ROWS)):
        sec = r["file"].split(" ")[0]
        rid = f"{sec}:{r['line']}"
        out.append({"id": rid, "tag": "e" + re.sub(r"[^0-9]", "_", rid), "sympy": r.get("sympy"),
                    "integrand": r["integrand"], "rubi": r["rubi"], "cls": r["cls"], "genus": r["genus"],
                    "residue_type": r["residue_type"], "answered": r.get("answered"), "route": r.get("route")})
    return out


def pass1(rows, chunk=400, secs=900):
    """toXY's problem for every row (Lean): row['xy'] = (kind, n, num, den) | 'none' | error"""
    os.makedirs(WORK, exist_ok=True)
    todo = []
    for r in rows:
        try:
            if not r["sympy"]:
                raise Refuse("no sympy text")
            r["tree"] = tree_of(r["sympy"])
            todo.append(r)
        except Exception as ex:   # noqa: BLE001 (the sugar's Reject, sympy errors)
            r["xy"] = f"no sugar: {type(ex).__name__}: {ex}"[:200]
    byid = {r["tag"]: r for r in todo}
    for k in range(0, len(todo), chunk):
        part = todo[k:k + chunk]
        f = os.path.join(WORK, f"pass1_{k // chunk}.lean")
        with open(f, "w") as fh:
            fh.write(lean_header() + "\n")
            for r in part:
                fh.write(f'#eval IO.println (probe "{r["tag"]}" {lean_sugar(r["tree"])})\n')
            fh.write("end StageP\n")
        rc, out, dt, peak = run_lean(f, secs)
        print(f"pass1 chunk {k // chunk}: rc {rc}, {dt:.0f} s, {peak:.0f} MB", file=sys.stderr)
        for line in out.splitlines():
            ps = line.split("\t")
            if ps[0] in byid:
                byid[ps[0]]["xy"] = ps[1:] if len(ps) > 2 else ps[1]
    for r in todo:
        r.setdefault("xy", "pass1: no output")
    return rows


def _q(s):
    return sp.Rational(s)


def produce_row(r, secs=300, mem_gb=4):
    """worker: the producer on one candidate row, under a time and memory limit"""
    import signal
    resource.setrlimit(resource.RLIMIT_AS, (mem_gb * 2 ** 30, resource.getrlimit(resource.RLIMIT_AS)[1]))
    IRR.clear()

    def alarm(*_):
        raise TimeoutError
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(secs)
    t0 = time.time()
    res = {"id": r["id"], "tag": r["tag"]}
    try:
        tree = tree_of(r["sympy"])
        n, an, ad = problem(tree)
        _, ln, lnum, lden = r["xy"]
        num = P(sum(_q(c) * x ** i for i, c in enumerate(parse_qlist(lnum))))
        den = P(sum(_q(c) * x ** i for i, c in enumerate(parse_qlist(lden))))
        if int(ln) != n or num != an or den != ad:
            raise Refuse(f"problem mismatch: Lean n={ln} a=({num.as_expr()})/({den.as_expr()}), "
                         f"Python n={n} a=({an.as_expr()})/({ad.as_expr()})")
        text, meta = produce(r["tag"], n, an, ad, tree)
        res.update(status="produced", lean=text + "\n" + f'#eval IO.println (run6 "{r["tag"]}" {lean_sugar(tree)} '
                   f'St_{r["tag"]} Ce_{r["tag"]})\n', meta=meta)
    except TimeoutError:
        res.update(status="timeout")
    except Refuse as ex:
        res.update(status="refused", reason=str(ex))
    except MemoryError:
        res.update(status="memory")
    except Exception as ex:   # noqa: BLE001 (a producer bug: recorded, not hidden)
        res.update(status="error", reason=f"{type(ex).__name__}: {ex}"[:300])
    finally:
        signal.alarm(0)
    res["secs"] = round(time.time() - t0, 2)
    res["peak_mb"] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
    return res


def parse_qlist(s):
    return [t.strip() for t in s.strip()[1:-1].split(",") if t.strip()]


def produce_all(cands, jobs=8, secs=300):
    from concurrent.futures import ProcessPoolExecutor
    out = []
    import multiprocessing as mp
    from concurrent.futures import as_completed
    with ProcessPoolExecutor(max_workers=jobs, mp_context=mp.get_context("fork")) as ex:
        futs = {ex.submit(produce_row, r, secs): r for r in cands}
        for fu in as_completed(futs):
            try:
                res = fu.result()
            except Exception as e:   # noqa: BLE001 (a worker killed, e.g. by the memory limit)
                r = futs[fu]
                res = {"id": r["id"], "tag": r["tag"], "status": "error", "reason": f"worker: {e}"[:200],
                       "secs": None, "peak_mb": None}
            out.append(res)
            print(f"  {res['id']}: {res['status']} {res.get('reason', '')[:100]} ({res['secs']} s)", file=sys.stderr)
    return out


def lean_batches(prods, batch=8, jobs=4, secs=300, tag="b"):
    """run the produced entries through `routeExpr6` in Lean; {tag: (answer line, batch stats)}"""
    from concurrent.futures import ThreadPoolExecutor
    os.makedirs(WORK, exist_ok=True)
    groups = [prods[k:k + batch] for k in range(0, len(prods), batch)]

    def one(k):
        f = os.path.join(WORK, f"{tag}_{k}.lean")
        with open(f, "w") as fh:
            fh.write(lean_header() + "\n" + "\n".join(p["lean"] for p in groups[k]) + "\nend StageP\n")
        rc, out, dt, peak = run_lean(f, secs)
        return k, rc, out, dt, peak
    got = {}
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for k, rc, out, dt, peak in ex.map(one, range(len(groups))):
            tags = {p["tag"] for p in groups[k]}
            for line in out.splitlines():
                ps = line.split("\t")
                if ps[0] in tags:
                    got[ps[0]] = {"answer": ps[1], "diag": "\t".join(ps[2:]), "batch": f"{tag}_{k}",
                                  "batch_secs": round(dt), "batch_peak_mb": round(peak), "batch_rc": rc}
            errs = [l for l in out.splitlines() if "error" in l.lower()][:3]
            print(f"lean {tag}_{k}: rc {rc}, {dt:.0f} s, {peak:.0f} MB, {len(groups[k])} entries"
                  + (f"; {errs}" if errs else ""), file=sys.stderr)
    return got


def agree(answer, rubi):
    if answer.startswith("gc ") and "integral" in answer:
        return "yes" if rubi == "elementary" else "NO"
    if answer.startswith("gc ") and "notElementary" in answer:
        return "yes" if rubi == "special" else "NO"
    return "-"


def reach(jobs=12, ljobs=4, batch=10, psecs=300, lsecs=600):
    os.makedirs(WORK, exist_ok=True)
    t0 = time.time()
    p1 = os.path.join(WORK, "pass1.json")
    if os.path.exists(p1):
        rows = json.load(open(p1))
    else:
        rows = pass1(load_rows())
        json.dump([{k: v for k, v in r.items() if k != "tree"} for r in rows], open(p1, "w"), indent=0)
    cands = [r for r in rows if isinstance(r["xy"], list) and r["xy"][0] == "g0"]
    print(f"pass 1: {len(rows)} rows, {len(cands)} with toXY route g0", file=sys.stderr)
    t1 = time.time()
    prods = produce_all(cands, jobs=jobs, secs=psecs)
    t2 = time.time()
    json.dump(prods, open(os.path.join(WORK, "prods.json"), "w"))
    ok = [p for p in prods if p["status"] == "produced"]
    got = lean_batches(ok, batch=batch, jobs=ljobs, secs=lsecs, tag="reach")
    miss = [p for p in ok if p["tag"] not in got]
    if miss:   # one at a time, with a longer limit
        got.update(lean_batches(miss, batch=1, jobs=ljobs, secs=2 * lsecs, tag="solo"))
    # routeExpr5's answer where the producer refused (no GC producer)
    bycand = {r["id"]: r for r in cands}
    nop = [{"tag": p["tag"], "lean": f'#eval IO.println (run5 "{p["tag"]}" {lean_sugar(tree_of(bycand[p["id"]]["sympy"]))})'}
           for p in prods if p["status"] != "produced"]
    got5 = lean_batches(nop, batch=60, jobs=ljobs, secs=lsecs, tag="r5")
    t3 = time.time()
    byid = {p["id"]: p for p in prods}
    table = []
    for r in cands:
        p = byid[r["id"]]
        g = got.get(r["tag"], {})
        if p["status"] != "produced":
            g = got5.get(r["tag"], {})
        ans = g.get("answer", "no Lean output")
        r5 = ("rootOverLog" if ans.startswith("gc") or ans == "base rootOverLog" else
              ans.replace("base ", "") if ans.startswith("base") else "-")
        table.append({"id": r["id"], "integrand": r["integrand"], "cls": r["cls"], "genus": r["genus"],
                      "n": r["xy"][1], "rubi": r["rubi"], "residue_type": r["residue_type"],
                      "answered_on_main": r["answered"], "producer": p["status"],
                      "reason": p.get("reason", ""), "prod_secs": p["secs"], "prod_peak_mb": p["peak_mb"],
                      "meta": p.get("meta"), "routeExpr5": r5, "routeExpr6": ans, "diag": g.get("diag", ""),
                      "agree": agree(ans, r["rubi"]), "batch": g.get("batch"),
                      "batch_secs": g.get("batch_secs"), "batch_peak_mb": g.get("batch_peak_mb")})
    json.dump(table, open(os.path.join(WORK, "reach.json"), "w"), indent=0)
    print(f"times: pass 1 cached or {t1 - t0:.0f} s; producer {t2 - t1:.0f} s; Lean {t3 - t2:.0f} s",
          file=sys.stderr)
    return table


# ------------------------------------------------------------------ self-test (rules 9, 9b)
ST_CASES = [  # (tag, sympy text, expected routeExpr6 answer)
    ("r3077", "(1 + x**(-2))**(1/3)/x**3", "gc gi5a integral/0"),
    ("r3078", "(1 + x**(-2))**(5/3)/x**3", "gc gi5a integral/0"),
    ("r1598", "sqrt((x**2 - 1)**2/(x*(x**2 + 1)))/(x**2 + 1)", "gc gi5a integral/0"),
    ("r1599", "sqrt((x**2 - 1)**2/(x**3 + x))/(x**2 + 1)", "gc gi5a integral/0"),
    ("p8", "(1 + x**4)**(-1/3)", "gc gi5a notElementary/0"),
    ("dd", "x**2/(1 - x**3)**(1/3)", "gc gi5a integral/0"),
    ("ell", "1/sqrt(x**3 + 1)", "gc gi5a notElementary/0"),
    ("ex1", "(2*x**3 + 3)/(x*sqrt(x**3 + 1))", "base rootOverLog"),
    # ADR 0032 amendment B: curves with no rational place (the Eisenstein witness)
    ("u1190", "1/(2 - 3*x**2)**(1/4)", "gc gi5a notElementary/0"),
    ("u1182", "1/(3*x**2 + 2)**(1/4)", "gc gi5a notElementary/0"),
    ("u1236", "x**7*sqrt(3*x**4 + 5)", "gc gi5a integral/0"),
]
B_ = "base rootOverLog"
HR = "run gi5a base Risch.GCInt.GRefuse.hermiteRejected"
NC = "run gi5a base Risch.GCInt.GRefuse.notCurve"
# (name, base tag, Lean: stored part, certificate, post-transformation; expected answer, expected diag)
ST_NEG = [
    ("stored numerator 2w (3077)", "r3077", "{ St_r3077 with num := St_r3077.num.modify 1 (pC 2 * ·) }", None, None,
     B_, "src false"),
    ("stored den x^4 (3077)", "r3077", "{ St_r3077 with den := pX ^ 4 }", None, None, B_, "src false"),
    ("3078's stored part on 3077", "r3077", "St_r3078", None, None, B_, "src false"),
    ("Eisenstein: U off (3077)", "r3077", "{ St_r3077 with U := pX ^ 3 }", None, None, B_, "deg false"),
    ("Eisenstein: pi = (x^2-1)^2, coprime pair valid, not squarefree (1598; 9b)", "r1598",
     "{ St_r1598 with pi := (pX ^ 2 - 1) ^ 2, U := pX ^ 3 + pX, s := 0, t := 0, u := ofList [1, 0, 3/4], "
     "v := ofList [0, 5/4, 0, -3/4] }", None, None, B_, "deg false"),
    ("Eisenstein: pi = x + 5, U = 1, both Bezout pairs valid (9b)", "r3077",
     "{ St_r3077 with pi := pX + 5, U := 1, s := 0, t := 1, u := 0, v := 1 }", None, None, B_, "deg false"),
    ("forged Hermite part 2h (3077)", "r3077", None,
     "{ Ce_r3077 with hw := { Ce_r3077.hw with h := ⟨Ce_r3077.hw.h.c.map (pC 2 * ·), Ce_r3077.hw.h.d⟩ } }", None, B_, HR),
    ("forged remainder 2r (dd: h = 0, r nonzero)", "dd", None,
     "{ Ce_dd with hw := { Ce_dd.hw with r := ⟨Ce_dd.hw.r.c.map (pC 2 * ·), Ce_dd.hw.r.d⟩ } }", None, B_, HR),
    ("remainder with a non-squarefree denominator claimed (9b: g itself as r, h = 0)", "r3077", None,
     "{ Ce_r3077 with hw := ⟨⟨[], 1⟩, Ce_r3077.g, 1, 0⟩ }", None, B_, HR),
    ("forged derivative matrix M11 + 1 (3077)", "r3077", None,
     "{ Ce_r3077 with dw := ⟨Ce_r3077.dw.E, Ce_r3077.dw.M.modify 1 (·.modify 1 (· + 1))⟩ }", None, B_, HR),
    ("a bad fibre dropped, cover adjusted (3077; 9b)", "r3077", None,
     "{ Ce_r3077 with s := ⟨Ce_r3077.s.fins.take 1, Ce_r3077.s.inf⟩, cov := ⟨Ce_r3077.cov.ex.take 1, "
     "Ce_r3077.cov.A, Ce_r3077.cov.Bc⟩ }", None, B_, NC),
    ("a place over infinity dropped (3077)", "r3077", None,
     "{ Ce_r3077 with s := ⟨Ce_r3077.s.fins, ⟨pX, Ce_r3077.s.inf.places.take 1, []⟩⟩, A := (true, 0, 0) }",
     None, B_, NC),
    ("a place's y-expansion coefficient off (1598)", "r1598", None,
     "{ Ce_r1598 with s := ⟨Ce_r1598.s.fins.modify 1 (fun fw => { fw with places := fw.places.modify 0 "
     "(fun w => { w with ys := w.ys.modify 3 (· + 1) }) }), Ce_r1598.s.inf⟩ }", None, B_, NC),
    ("a forged separating element at infinity (3077)", "r3077", None,
     "{ Ce_r3077 with s := ⟨Ce_r3077.s.fins, { Ce_r3077.s.inf with sep := [[1, 0, 0]] }⟩ }", None, B_, NC),
    ("the rational place pointed at a degree-2 place (3077)", "r3077", None,
     "{ Ce_r3077 with A := (false, 1, 0) }", None, B_, NC),
    # ADR 0032 amendment B: the witness is what admits a curve with no rational place
    ("amendment B: no witness on a curve with no rational place (1190)", "u1190", None,
     "{ Ce_u1190 with eis := default }", None, B_, NC),
    ("amendment B: witness U := 1, coprime pair valid (1190; 9b)", "u1190", None,
     "{ Ce_u1190 with eis := { Ce_u1190.eis with U := 1, u := 0, v := 1 } }", None, B_, NC),
    ("amendment B: witness pi := 1, both pairs trivially valid (1190; 9b)", "u1190", None,
     "{ Ce_u1190 with eis := { Ce_u1190.eis with pi := 1, U := Ce_u1190.eis.pi * Ce_u1190.eis.U, "
     "s := 1, t := 0, u := 1, v := 0 } }", None, B_, NC),
    ("L(D_inf) with d_0 lowered (dd: a basis element dropped; 9b)", "dd", None,
     "{ Ce_dd with lc := { Ce_dd.lc with d := Ce_dd.lc.d.modify 0 (· - 1) } }", None, B_,
     "run gi5a base Risch.GCInt.GRefuse.boundRejected"),
    ("a forged inconsistency vector on an integrable input (dd)", "dd", None, None,
     "fun c => { c with lin := .incons [[1], [0], [0]] }", B_, "run gi5a base Risch.GCInt.GRefuse.linRejected"),
    ("a forged zero solution on a non-integrable input (p8; 9b: claim integral)", "p8", None, None,
     "fun c => { c with lin := .sol ((gIdx 3 c.lc).map fun _ => 0) }", B_,
     "run gi5a base Risch.GCInt.GRefuse.linRejected"),
    ("3078's certificate on 3077's input", "r3077", None, "Ce_r3078", None, B_,
     "run gi5a base Risch.GCInt.GRefuse.sourceMismatch"),
]


def selftest():
    out = [lean_header()]
    sug = {}
    for tag, text, _ in ST_CASES:
        s, meta = entry_lean(tag, text)
        sug[tag] = lean_sugar(tree_of(text))
        out.append(s)
    for k, (name, tag, st, ce, post, _, _) in enumerate(ST_NEG):
        out.append(f"def StN{k} : GCStored := {st or 'St_' + tag}\ndef CeN{k} : GCert := {ce or 'Ce_' + tag}")
        out.append(f'#eval IO.println (run6f "neg{k}" {sug[tag]} StN{k} CeN{k} ({post or "id"}))')
    out.append("end StageP\n")
    os.makedirs(SCRATCH, exist_ok=True)
    f = os.path.join(SCRATCH, "SelfTest.lean")
    open(f, "w").write("\n".join(out))
    rc, txt, dt, peak = run_lean(f, 900)
    got = {l.split("\t")[0]: l.split("\t")[1:] for l in txt.splitlines() if "\t" in l}
    bad = []
    for tag, _, want in ST_CASES:
        ans = got.get(tag, ["(no output)"])
        print(f"honest {tag}: {ans[0]}" + (f"  [{ans[1]}]" if len(ans) > 1 else ""))
        if ans[0] != want:
            bad.append(f"{tag}: want {want}, got {ans}")
    for k, (name, tag, _, _, _, want, dg) in enumerate(ST_NEG):
        ans = got.get(f"neg{k}", ["(no output)", ""])
        ok = ans[0] == want and dg in "\t".join(ans[1:])
        print(f"negative control {k} ({name}): {ans[0]} | {' '.join(ans[1:])} -> {'refused as expected' if ok else 'NOT REFUSED AS EXPECTED'}")
        if not ok:
            bad.append(f"neg{k} {name}: want {want} with '{dg}', got {ans}")
    errs = [l for l in txt.splitlines() if "error" in l.lower()]
    print(f"Lean: rc {rc}, {dt:.0f} s, peak {peak:.0f} MB; {len(errs)} error lines")
    if bad or rc != 0 or errs:
        print("SELFTEST FAILED:\n  " + "\n  ".join(bad + errs[:5]))
        return 1
    print(f"selftest passed: {len(ST_CASES)} honest cases as expected, {len(ST_NEG)} negative controls refused "
          "by the intended check")
    return 0


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--expr")
    ap.add_argument("--entry")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--reach", action="store_true")
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("-o")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    if a.reach:
        reach(jobs=a.jobs)
        return
    if a.entry:
        rows = {r["id"]: r for r in load_rows()}
        r = rows[a.entry]
        tag, text = r["tag"], r["sympy"]
    else:
        tag, text = "e0", a.expr
    s, meta = entry_lean(tag, text)
    body = lean_header() + "\n" + s + "\nend StageP\n"
    if a.o:
        open(a.o, "w").write(body)
        print(json.dumps(meta))
    else:
        print(body)


if __name__ == "__main__":
    main()
