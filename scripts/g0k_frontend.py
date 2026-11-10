"""ADR 0012, stage S4: the front end and producer for G0 at level 0 over a quadratic field
(untrusted; Lean's `rischG0K` checks everything it writes).

For a user integrand with one square root of a rational function `a` of `x` whose squarefree part
is a conic `z² = r(x)` **without a rational point** (G0-Q's refusal "conic: no rational point
found", ADR 0009), and no exp/log steps:

1. Translate the integrand to the source (`XYExpr`, ADR 0009's `_Translator`, rules 1–2) and run
   ADR 0009's rule 3 (numerical cross-check of the source against SymPy, complex points).
2. Choose `K = ℚ(√d)` **from the residues** (ADR 0012, decision 3 and review M-1): try the point
   at infinity (`d` = squarefree part of `r`'s leading coefficient), the points over small
   rational `x₀`, then over the integrand's rational poles (`d` = squarefree part of `r(x₀)`).
   For each, parametrize the conic over `K` (`X`, `Y`, the coordinate `t`), transform the
   integrand (`g = f(X, Y)·X′(t)`), integrate it over `K` (polynomial part, Hermite reduction,
   then the log part, whose residues must all lie in `K`: for each irreducible factor `p` of the
   squarefree denominator over `K`, `A·(D′)⁻¹ mod p` is a constant `c`, and `c·log p` is a term).
   The first `K` with all residues in `K` is used.
3. Self-check, exactly over `K` (the Python mirror of `checkParamK`, `checkSrcK` and
   `checkIntegral`), and numerically (`F′(x) = f(x)` for the printed antiderivative `F` at complex
   sample points, with `√d` and `y` principal). Any failure refuses.
4. Lean text: the `G0KInput`, the `G0KWitness` (with the certificate), and a `#guard` on the run's
   answer.

Arithmetic in `K` is exact: SymPy's `QQ<sqrt(d)>` (an element `a + b√d` is `ANP([b, a])`).
Nothing here is trusted.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

import mpmath
import sympy as sp
from sympy import Rational

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0q_frontend as G  # noqa: E402

x, t = G.x, G.t


class Refuse(Exception):
    """The front end refuses the input."""


# ---------------------------------------------------------------------------------------------
# Rational functions of t over K = QQ<sqrt(d)>, exact
# ---------------------------------------------------------------------------------------------

def field_of(d: int):
    return sp.QQ.algebraic_field(sp.sqrt(d))


def ab(K, c) -> tuple[Rational, Rational]:
    """c = a + b·√d."""
    rep = K.convert(c).to_list()
    rep = [Rational(int(q.numerator), int(q.denominator)) for q in rep]
    if len(rep) == 0:
        return Rational(0), Rational(0)
    if len(rep) == 1:
        return rep[0], Rational(0)
    return rep[1], rep[0]


class RF:
    """num/den, Polys in t over K, den monic, gcd 1."""

    def __init__(self, K, num, den=None):
        self.K = K
        num = num if isinstance(num, sp.Poly) else sp.Poly(num, t, domain=K)
        den = sp.Poly(1, t, domain=K) if den is None else (
            den if isinstance(den, sp.Poly) else sp.Poly(den, t, domain=K))
        if den.is_zero:
            raise ZeroDivisionError("RF: zero denominator")
        g = num.gcd(den)
        num, den = num.quo(g), den.quo(g)
        lc = den.LC()
        self.num, self.den = num.quo_ground(lc), den.quo_ground(lc)

    @classmethod
    def const(cls, K, c):
        return cls(K, sp.Poly(K.convert(c), t, domain=K))

    def __add__(self, o):
        return RF(self.K, self.num * o.den + o.num * self.den, self.den * o.den)

    def __neg__(self):
        return RF(self.K, -self.num, self.den)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        return RF(self.K, self.num * o.num, self.den * o.den)

    def inv(self):
        if self.num.is_zero:
            raise ZeroDivisionError("RF: inverse of zero")
        return RF(self.K, self.den, self.num)

    def __truediv__(self, o):
        return self * o.inv()

    def __pow__(self, k: int):
        if k < 0:
            return self.inv() ** (-k)
        out = RF(self.K, sp.Poly(1, t, domain=self.K))
        for _ in range(k):
            out = out * self
        return out

    def deriv(self):
        return RF(self.K, self.num.diff(t) * self.den - self.num * self.den.diff(t), self.den ** 2)

    def is_zero(self):
        return self.num.is_zero

    def __eq__(self, o):
        return (self - o).is_zero()

    def degX(self):
        return max(self.num.degree(), self.den.degree())


def poly_subst(coeffs_hi_first, K, X: RF) -> RF:
    """p(X) by Horner, p given by its coefficients in K (highest first)."""
    out = RF(K, sp.Poly(0, t, domain=K))
    for c in coeffs_hi_first:
        out = out * X + RF.const(K, c)
    return out


def ratfun_subst(e, K, X: RF) -> RF:
    """e(X) for e a rational function of x with coefficients in K (a SymPy expression; `w` is not
    allowed here: coefficients are SymPy numbers in K)."""
    num, den = sp.fraction(sp.cancel(sp.sympify(e)))
    pn = sp.Poly(num, x, domain=K)
    pd = sp.Poly(den, x, domain=K)
    return poly_subst(pn.all_coeffs(), K, X) / poly_subst(pd.all_coeffs(), K, X)


def xy_rf(e, K, X: RF, Y: RF) -> RF:
    """An XYExpr written in t (toTK): None-free, raising Refuse on a zero inverse or a gen."""
    tag = e[0]
    if tag == "x":
        return X
    if tag == "y":
        return Y
    if tag == "gen":
        raise Refuse("a generator at level 0")
    if tag == "rat":
        q = e[1]
        return RF.const(K, Rational(q.numerator, q.denominator))
    if tag == "add":
        return xy_rf(e[1], K, X, Y) + xy_rf(e[2], K, X, Y)
    if tag == "neg":
        return -xy_rf(e[1], K, X, Y)
    if tag == "mul":
        return xy_rf(e[1], K, X, Y) * xy_rf(e[2], K, X, Y)
    if tag == "inv":
        v = xy_rf(e[1], K, X, Y)
        if v.is_zero():
            raise Refuse("the source has an inverse of zero in t")
        return v.inv()
    if tag == "pow":
        return xy_rf(e[1], K, X, Y) ** e[2]
    raise ValueError(e)


# ---------------------------------------------------------------------------------------------
# Integration over K: polynomial part, Hermite reduction, the log part with residues in K
# ---------------------------------------------------------------------------------------------

def poly_integral(P: sp.Poly) -> sp.Poly:
    K = P.domain
    cs = [K.convert(c) for c in P.all_coeffs()][::-1]           # low first
    out = [K.zero] + [c * K.convert(Rational(1, i + 1)) for i, c in enumerate(cs)]
    return sp.Poly(out[::-1], t, domain=K)


def ext_euclid(a, b, c):
    """s, r with s·a + r·b = c, deg s < deg b (a, b coprime)."""
    s_, r_, h = a.gcdex(b)
    q, rem = c.div(h)
    if not rem.is_zero:
        raise Refuse("internal: extended Euclid")
    s_, r_ = s_ * q, r_ * q
    if b.degree() > 0:
        qq, s_ = s_.div(b)
        r_ = r_ + qq * a
    return s_, r_


def hermite(A, D, K):
    """Bronstein's HermiteReduce (Mack's linear version, Symbolic Integration I, §2.2):
    A/D = g′ + A*/D* with D* squarefree. Returns (g as RF, A*, D*)."""
    g = RF(K, sp.Poly(0, t, domain=K))
    Dm = D.gcd(D.diff(t))
    Ds = D.quo(Dm)
    while Dm.degree() > 0:
        Dm2 = Dm.gcd(Dm.diff(t))
        Dms = Dm.quo(Dm2)
        B, C = ext_euclid((-Ds * Dm.diff(t)).quo(Dm), Dms, A)
        A = C - B.diff(t) * Ds.quo(Dms)
        g = g + RF(K, B, Dm)
        Dm = Dm2
    return g, A, Ds


@dataclass
class Cert:
    v: RF
    logs: list           # (c in K, monic Poly p over K)


def integrate_over(g: RF) -> Cert | None:
    """A certificate for ∫ g over K, or None if a residue is outside K."""
    K = g.K
    Q, R = g.num.div(g.den)
    v = RF(K, poly_integral(Q))
    if R.is_zero:
        return Cert(v, [])
    h, A, Ds = hermite(R, g.den, K)
    v = v + h
    Q2, A = A.div(Ds)
    v = v + RF(K, poly_integral(Q2))
    logs = []
    if A.is_zero:
        return Cert(v, logs)
    dD = Ds.diff(t)
    _, facs = Ds.factor_list()
    for p, _e in facs:
        p = p.monic()
        inv, _, _ = dD.gcdex(p)
        c = (A * inv).rem(p)
        if c.degree() > 0:
            return None
        cv = K.convert(c.LC()) if not c.is_zero else K.zero
        if cv != K.zero:
            logs.append((cv, p))
    return Cert(v, logs)


def check_cert(g: RF, C: Cert) -> bool:
    """The Python mirror of `checkIntegral`: g = v′ + Σ c·p′/p, exactly."""
    K = g.K
    rhs = C.v.deriv()
    for c, p in C.logs:
        if p.is_zero:
            return False
        rhs = rhs + RF.const(K, c) * RF(K, p.diff(t), p)
    return rhs == g


# ---------------------------------------------------------------------------------------------
# The conic over K
# ---------------------------------------------------------------------------------------------

def sqfree_int(q) -> int:
    q = Rational(q)
    n = int(q.p) * int(q.q)
    s = -1 if n < 0 else 1
    m = 1
    for p, e in sp.factorint(abs(n)).items():
        if e % 2:
            m *= p
    return s * m


def split_radicand(a):
    """a = (s/q)² · r up to the squares: y = s·z/q with z² = r, r squarefree in x with a
    squarefree integer content (as ADR 0009's `_param2`)."""
    p, q = sp.fraction(sp.cancel(a))
    P = sp.Poly(sp.expand(p * q), x)
    c, facs = P.factor_list()
    c = Rational(c)
    s, r = sp.Integer(1), sp.Integer(1)
    for f_, e in facs:
        fe = f_.as_expr()
        s *= fe ** (e // 2)
        r *= fe ** (e % 2)
    sign = 1 if c > 0 else -1
    k, N0 = G._sq_int(abs(int(c.p)) * int(c.q))
    s = s * Rational(k, int(c.q))
    r = sp.expand(r * sign * N0)
    return s, q, r


def candidates(r, poles):
    """(kind, d, x0): the point at infinity, small rational x0, then the rational poles."""
    R = sp.Poly(r, x)
    al = Rational(R.all_coeffs()[0])
    out = [("inf", sqfree_int(al), None)]
    seen = {sqfree_int(al)}
    small = [0, 1, -1, 2, -2, Rational(1, 2), Rational(-1, 2), 3, -3]
    for x0 in small + sorted(set(poles) - set(small)):
        v = R.eval(x0)
        if v == 0:
            continue
        d = sqfree_int(v)
        if d == 1:
            raise Refuse(f"a rational point at x = {x0}: G0-Q's case (rischG0With)")
        if d not in seen:
            seen.add(d)
            out.append(("pt", d, Rational(x0)))
    return out


@dataclass
class ProblemK:
    text: str
    f: object
    a: object                 # the radicand, rational in x
    src_f: tuple
    d: int
    kind: str
    x0: object
    coord: list               # coefficients of y^i, rational functions of x over K (SymPy, sqrt(d))
    X: RF
    Y: RF
    stored_f: RF
    g: RF
    cert: Cert
    tried: list = field(default_factory=list)

    @property
    def K(self):
        return self.X.K


def param_over(K, d, r, s, q, kind, x0):
    """(coord, X, Y) over K = QQ<sqrt(d)> for z² = r, y = s·z/q."""
    R = sp.Poly(r, x)
    al, be, ga = [Rational(c) for c in R.all_coeffs()]
    sd = sp.sqrt(d)
    T = RF(K, sp.Poly(t, t, domain=K))
    if kind == "inf":
        k = sp.sqrt(al / d)
        if not k.is_Rational:
            raise Refuse("internal: the point at infinity")
        s0 = k * sd
        X = (RF.const(K, ga) - T ** 2) / (RF.const(K, 2 * s0) * T - RF.const(K, be))
        Z = T + RF.const(K, s0) * X
        coord = [sp.expand(-s0 * x), sp.cancel(q / s)]
    else:
        v = R.eval(x0)
        k = sp.sqrt(v / d)
        if not k.is_Rational:
            raise Refuse("internal: the point over x0")
        z0 = k * sd
        dr = R.diff(x).eval(x0)
        u = (RF.const(K, dr) - RF.const(K, 2 * z0) * T) / (T ** 2 - RF.const(K, al))
        X = RF.const(K, x0) + u
        Z = RF.const(K, z0) + T * u
        coord = [sp.cancel(-z0 / (x - x0)), sp.cancel(q / (s * (x - x0)))]
    Y = ratfun_subst(s / q, K, X) * Z
    return coord, X, Y


def check_param_k(K, a, coord, X: RF, Y: RF) -> bool:
    """The Python mirror of `checkParamK` (n = 2)."""
    if not (Y ** 2 == ratfun_subst(a, K, X)):
        return False
    acc = RF(K, sp.Poly(0, t, domain=K))
    for i, ci in enumerate(coord):
        acc = acc + ratfun_subst(ci, K, X) * Y ** i
    if not (acc == RF(K, sp.Poly(t, t, domain=K))):
        return False
    return X.degX() == 2


def rational_poles(f, a_tree):
    fr = f.replace(lambda u: u.is_Pow and u.base == a_tree, lambda u: sp.Integer(1))
    with sp.evaluate(True):
        fr = sp.cancel(fr.doit())
    den = sp.fraction(sp.together(fr))[1]
    if not den.has(x):
        return []
    return [Rational(p) for p in sp.roots(sp.Poly(den, x), filter="Q").keys()]


def translate_k(text: str, *, numeric=True) -> ProblemK:
    f = G.parse(text) if isinstance(text, str) else text
    try:
        a_tree, a, n = G.find_radical(f)
    except G.Refuse as e:
        raise Refuse(str(e))
    if n != 2:
        raise Refuse(f"index {n}: M1 is square roots only")
    tr = G._Translator(a_tree, n)
    try:
        src = tr.go(f)
    except G.Refuse as e:
        raise Refuse(str(e))
    if tr.steps:
        raise Refuse("exp/log steps: M1 is level 0 only")
    try:
        G.crosscheck(G.Problem(f, n, a, [], None, None, [], [], src))
    except G.Refuse as e:
        raise Refuse(str(e))
    try:
        G.parametrize(2, a)
    except G.Refuse as e:
        if "no rational point" not in str(e):
            raise Refuse(str(e))
    else:
        raise Refuse("the conic has a rational point: G0-Q's case (rischG0With)")
    s, q, r = split_radicand(a)
    if sp.Poly(r, x).degree() != 2:
        raise Refuse("internal: not a conic")
    tried = []
    for kind, d, x0 in candidates(r, rational_poles(f, a_tree)):
        K = field_of(d)
        coord, X, Y = param_over(K, d, r, s, q, kind, x0)
        if not check_param_k(K, a, coord, X, Y):
            raise Refuse(f"internal: the parametrization over Q(sqrt({d})) fails checkParamK")
        fs = xy_rf(src, K, X, Y)
        g = fs * X.deriv()
        C = integrate_over(g)
        tried.append((kind, d, x0, C is not None))
        if C is None:
            continue
        if not check_cert(g, C):
            raise Refuse(f"internal: the certificate over Q(sqrt({d})) fails the self-check")
        P = ProblemK(text if isinstance(text, str) else str(text), f, a, src, d, kind, x0, coord,
                     X, Y, fs, g, C, tried)
        if numeric:
            numeric_check(P)
        return P
    raise Refuse("no candidate field: residues outside every Q(sqrt(d)) tried ["
                 + ", ".join(f"{k} d={d}" + (f" x0={x0}" if x0 is not None else "")
                             for k, d, x0, _ in tried) + "]")


# ---------------------------------------------------------------------------------------------
# The numerical check of the printed antiderivative (Rubi comparison: F′ = f)
# ---------------------------------------------------------------------------------------------

def _num_K(K, d, c):
    a_, b_ = ab(K, c)
    return mpmath.mpf(a_.p) / a_.q + mpmath.mpf(b_.p) / b_.q * mpmath.sqrt(d)


def _num_poly(K, d, p: sp.Poly, tv):
    out = mpmath.mpc(0)
    for c in p.all_coeffs():
        out = out * tv + _num_K(K, d, c)
    return out


def _num_rf(K, d, h: RF, tv):
    return _num_poly(K, d, h.num, tv) / _num_poly(K, d, h.den, tv)


def _num_coord(P: ProblemK, xv, yv):
    sd = mpmath.sqrt(P.d)
    tv = mpmath.mpc(0)
    for i, ci in enumerate(P.coord):
        num = sp.lambdify([x, sp.Symbol("SD")], sp.sympify(ci).subs(sp.sqrt(P.d), sp.Symbol("SD")),
                          modules="mpmath")
        tv += num(xv, sd) * yv ** i
    return tv


def antiderivative(P: ProblemK, xv):
    """F(x) = v(t) + Σ c·log p(t), t = Σ coord[i](x)·yⁱ, y = principal √a(x), √d principal."""
    yv = mpmath.sqrt(G._eval_ratfun(P.a, xv))
    tv = _num_coord(P, xv, yv)
    K = P.K
    out = _num_rf(K, P.d, P.cert.v, tv)
    for c, p in P.cert.logs:
        out += _num_K(K, P.d, c) * mpmath.log(_num_poly(K, P.d, p, tv))
    return out


def numeric_check(P: ProblemK, min_ok=6):
    mpmath.mp.dps = 40
    ok = 0
    for xv in G.sample_points():
        try:
            dF = mpmath.diff(lambda u: antiderivative(P, u), xv)
            fv = G._sym_num(P.f, xv)
        except (ZeroDivisionError, ValueError):
            continue
        if not G._close(dF, fv):
            raise Refuse(f"numeric check: F′ ≠ f at x = {mpmath.nstr(xv, 6)}")
        ok += 1
    if ok < min_ok:
        raise Refuse(f"numeric check: only {ok} usable sample points")


# ---------------------------------------------------------------------------------------------
# Lean text
# ---------------------------------------------------------------------------------------------

def lean_q(q) -> str:
    q = Rational(q)
    return f"({q.p} : ℚ)" if q.q == 1 else f"({q.p}/{q.q} : ℚ)"


def lean_K(K, d, c) -> str:
    a_, b_ = ab(K, c)
    return f"(⟨{lean_q(a_)}, {lean_q(b_)}⟩ : QF ({d}))"


def lean_polyK(K, d, p: sp.Poly) -> str:
    """A Poly in t over K, as a term of `LvlK (QF d) 0` (in `tt`)."""
    terms = []
    for (e,), c in p.terms():
        cs = f"cc {lean_K(K, d, c)}"
        terms.append(cs if e == 0 else (f"{cs} * tt" if e == 1 else f"{cs} * tt ^ {e}"))
    return " + ".join(terms) if terms else "0"


def lean_rfK(h: RF, d) -> str:
    n = lean_polyK(h.K, d, h.num)
    if h.den.degree() == 0 and h.K.convert(h.den.LC()) == h.K.one:
        return f"({n})"
    return f"(({n}) / ({lean_polyK(h.K, d, h.den)}))"


def lean_cpolyK(K, d, p: sp.Poly) -> str:
    terms = []
    for (e,), c in p.terms():
        cs = f"CPolynomial.C {lean_K(K, d, c)}"
        terms.append(cs if e == 0 else (f"{cs} * CPolynomial.X" if e == 1 else
                                        f"{cs} * CPolynomial.X ^ {e}"))
    return " + ".join(terms) if terms else "0"


def lean_ratQ(e) -> str:
    """A rational function of x over ℚ, as a term of `Lvl 0` (in `xq`)."""
    num, den = sp.fraction(sp.cancel(sp.sympify(e)))

    def poly(p):
        P = sp.Poly(p, x)
        ts = []
        for (k,), c in P.terms():
            cs = f"({lean_q(c)} : Lvl 0)"
            ts.append(cs if k == 0 else (f"{cs} * xq" if k == 1 else f"{cs} * xq ^ {k}"))
        return " + ".join(ts) if ts else "0"
    return f"({poly(num)})" if den == 1 else f"(({poly(num)}) / ({poly(den)}))"


def lean_coordK(K, d, ci) -> str:
    """A coordinate coefficient (rational in x over K), as a term of `LvlK (QF d) 0` (x read as
    `tt`, the level-0 variable)."""
    num, den = sp.fraction(sp.cancel(sp.sympify(ci)))
    pn = sp.Poly(num, x, domain=K)
    pd = sp.Poly(den, x, domain=K)
    lc = pd.LC()
    pn, pd = pn.quo_ground(lc), pd.quo_ground(lc)
    h = RF(K, sp.Poly(pn.as_expr().subs(x, t), t, domain=K),
           sp.Poly(pd.as_expr().subs(x, t), t, domain=K))
    return lean_rfK(h, d)


def lean_input(P: ProblemK, name: str) -> str:
    K, d = P.K, P.d
    coord = ", ".join(lean_coordK(K, d, c) for c in P.coord)
    return (f"def {name} : G0KInput (QF ({d})) :=\n"
            f"  {{ n := 2, a := {lean_ratQ(P.a)},\n"
            f"    coord := [{coord}],\n"
            f"    src := ⟨[], {G.xy_lean(P.src_f)}⟩,\n"
            f"    f := {lean_rfK(P.stored_f, d)} }}\n")


def lean_witness(P: ProblemK, name: str) -> str:
    K, d = P.K, P.d
    logs = ", ".join(f"({lean_K(K, d, c)}, {lean_cpolyK(K, d, p)})" for c, p in P.cert.logs)
    return (f"def {name} : G0KWitness (QF ({d})) :=\n"
            f"  {{ X := {lean_rfK(P.X, d)},\n"
            f"    Y := {lean_rfK(P.Y, d)},\n"
            f"    integral := some {{ v := (show Frac (QF ({d})) from {lean_rfK(P.cert.v, d)}).1,\n"
            f"                       logs := [{logs}] }} }}\n")


LEAN_HEADER = """import Risch

open Risch Risch.G0 Risch.G0K CompPoly

/-- `t`, level 0's variable over `K`. -/
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
/-- A constant of `K` in `K(t)`. -/
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
/-- `x` in `ℚ(x)` (radicands are rational). -/
abbrev xq : Lvl 0 := Lvl.x 0

def tagK {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : G0KInput K} :
    G0KResult i → String
  | .integral .. => "integral"
  | .refused .noCertificate => "refused:noCertificate"
  | .refused .certificateRejected => "refused:certificateRejected"
  | .refused .sourceMismatch => "refused:sourceMismatch"
  | .refused .noIntegral => "refused:noIntegral"
  | .refused .integralRejected => "refused:integralRejected"
"""


def lean_fact(d: int) -> str:
    return (f"instance : Fact (¬ IsSquare ({d} : ℚ)) := QF.fact_not_isSquare (by decide +kernel)\n")


def printed_antiderivative(P: ProblemK) -> str:
    """The answer as text: v + Σ c·log p, in t, with t's definition."""
    sd = sp.sqrt(P.d)
    K = P.K

    def kexpr(c):
        a_, b_ = ab(K, c)
        return a_ + b_ * sd

    def pexpr(p):
        return sum(kexpr(c) * t ** e for (e,), c in p.terms())
    v = pexpr(P.cert.v.num) / pexpr(P.cert.v.den)
    F = v + sum(kexpr(c) * sp.log(pexpr(p)) for c, p in P.cert.logs)
    T = sum(sp.sympify(c) * sp.Symbol("y") ** i for i, c in enumerate(P.coord))
    return f"{sp.sstr(F)}, t = {sp.sstr(T)}"


if __name__ == "__main__":
    P = translate_k(sys.argv[1])
    print(f"K = Q(sqrt({P.d})) via {P.kind}" + (f" x0 = {P.x0}" if P.x0 is not None else ""))
    print("antiderivative:", printed_antiderivative(P))
