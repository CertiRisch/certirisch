"""ADR 0011, stage S4: the front end and the producer for `rischHyp` (untrusted).

From a SymPy integrand f(x) with one quadratic radical, produce a `HypInput` (the curve P, the
source `XYExpr`, the stored A, B) and a `HypCert` (Bézout pair s, t; Hermite part h; a solution b
or an inconsistency vector λ), written as Lean text. Nothing here is trusted: Lean's checks
(`checkCurve`, `checkSrcH`, `isPoly c_r`, `checkInf`, `checkLin`) decide; a wrong producer can
only cause a refusal (H8, H9).

Front-end rules (ADR 0009's, for n = 2; scripts/g0q_frontend.py supplies parsing and rule 3):
  1. One radical, stated syntactically: every radical subterm is Pow(a, k/2) with the same base
     a (structurally, as written). a must be s^2 * P with s a positive rational and P in Z[x]
     squarefree of degree >= 3 (so a^(1/2) = s * sqrt(P) for the principal branch). Anything
     else is refused: a denominator or a non-constant square factor in a (branch-sensitive,
     review R6), degree <= 2 (ADRs 0009/0010), several radicands.
  2. The source is the expression as written, a^(k/2) -> (s*y)^k; no other rewriting.
  3. Numerical cross-check (g0q_frontend.crosscheck): the source evaluated with y := principal
     sqrt(P) against the SymPy integrand at seeded points on x > 0, x < 0 and in the plane.
The stored (A, B) are computed from the source by the same arithmetic as Lean's `toH`.

The producer follows notes/research/adr11-producer-proto.py: Hermite part h = n/E, the
remainder c_r = (B - (h' + h P'/(2P))) P, and the system 2P b' + P' b = 2 c_r
(deg b <= deg c_r + 1 - deg P): a solution b, or a left-null vector λ of the columns with
λ(2 c_r) != 0.
"""

import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp
from sympy import Add, Mul, Pow, Rational, cancel

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0q_frontend as g0  # noqa: E402

x = g0.x


class Refuse(Exception):
    """The front end refuses the input (`noCertificate`), with a reason."""


# ---------------------------------------------------------------------------------------------
# Rule 1 and 2: the curve and the source
# ---------------------------------------------------------------------------------------------

def curve_of(a_val):
    """a = s^2 * P with s > 0 rational, P in Z[x] squarefree of degree >= 3."""
    num, den = sp.fraction(cancel(a_val))
    if sp.degree(den, x) > 0:
        raise Refuse("radicand has a denominator (branch-sensitive)")
    poly = sp.Poly(sp.expand(num / den), x)
    cont, prim = poly.primitive()           # poly = cont * prim, prim in Z[x] primitive
    if sp.degree(prim, x) < 3:
        raise Refuse(f"degree {sp.degree(prim, x)} <= 2 (genus 0: ADRs 0009/0010)")
    if sp.gcd(prim, prim.diff(x)).degree() > 0:
        raise Refuse("radicand not squarefree (a non-constant square factor: branch-sensitive)")
    cont = Rational(cont)
    if cont <= 0:
        raise Refuse("non-positive content")
    # cont = s^2 * k0 with k0 a squarefree integer
    pn, pd = int(cont.p), int(cont.q)
    sq_n, k_n = g0._sq_int(pn)
    sq_d, k_d = g0._sq_int(pd)
    # cont = (sq_n^2 k_n) / (sq_d^2 k_d) = (sq_n / (sq_d k_d))^2 * (k_n k_d)
    s = Rational(sq_n, sq_d * k_d)
    k0 = k_n * k_d
    P = sp.expand(k0 * prim.as_expr())
    assert sp.expand(s ** 2 * P - poly.as_expr()) == 0
    return s, P


class _Translator(g0._Translator):
    """g0's translator, with a^(k/2) -> (s*y)^k."""

    def __init__(self, a, s):
        super().__init__(a, 2)
        self.s = s

    def go(self, e):
        if isinstance(e, Pow) and g0._is_radical(e):
            v = g0._exp_value(e.exp)
            if e.base != self.a or v.q != 2:
                raise Refuse("rule 1")
            k = int(v.p)
            sy = ("y",) if self.s == 1 else ("mul", self.rat(self.s), ("y",))
            body = sy if abs(k) == 1 else ("pow", sy, abs(k))
            return body if k > 0 else ("inv", body)
        return super().go(e)


# the stored integrand: Lean's `toH`, exactly (a + b y modulo y^2 - P; inverse by the norm)
def to_h(e, P):
    tag = e[0]
    if tag == "x":
        return (x, sp.Integer(0))
    if tag == "y":
        return (sp.Integer(0), sp.Integer(1))
    if tag == "rat":
        return (Rational(e[1].numerator, e[1].denominator), sp.Integer(0))
    if tag == "add":
        u, v = to_h(e[1], P), to_h(e[2], P)
        return (cancel(u[0] + v[0]), cancel(u[1] + v[1]))
    if tag == "neg":
        u = to_h(e[1], P)
        return (-u[0], -u[1])
    if tag == "mul":
        u, v = to_h(e[1], P), to_h(e[2], P)
        return (cancel(u[0] * v[0] + u[1] * v[1] * P), cancel(u[0] * v[1] + u[1] * v[0]))
    if tag == "inv":
        u = to_h(e[1], P)
        n = cancel(u[0] ** 2 - u[1] ** 2 * P)
        if n == 0:
            raise Refuse("inverse of an element of norm 0")
        return (cancel(u[0] / n), cancel(-u[1] / n))
    if tag == "pow":
        u = to_h(e[1], P)
        out = (sp.Integer(1), sp.Integer(0))
        for _ in range(e[2]):
            out = (cancel(out[0] * u[0] + out[1] * u[1] * P), cancel(out[0] * u[1] + out[1] * u[0]))
        return out
    raise Refuse(f"unsupported source node {tag}")


class Problem:
    def __init__(self, f, a, s, P, src):
        # `a` is what rule 3 evaluates y from (g0q_frontend.crosscheck): y = principal sqrt(P);
        # the radicand as written is `written`
        self.f, self.written, self.a, self.n, self.s, self.P, self.src_f = f, a, P, 2, s, P, src
        self.steps, self.step_sym = [], []
        self.A, self.B = to_h(src, P)


def translate(f, *, check=True):
    """A SymPy integrand (unevaluated tree) -> Problem, or Refuse."""
    try:
        a, a_val, n = g0.find_radical(f)
    except g0.Refuse as ex:
        raise Refuse(str(ex))
    if n != 2:
        raise Refuse(f"radical of index {n}")
    s, P = curve_of(a_val)
    tr = _Translator(a, s)
    try:
        src = tr.go(f)
    except g0.Refuse as ex:
        raise Refuse(str(ex))
    if tr.steps:
        raise Refuse("exp/log in the integrand (stage 3)")
    pr = Problem(f, a, s, P, src)
    if check:
        try:
            g0.crosscheck(pr)
        except g0.Refuse as ex:
            raise Refuse(str(ex))
    return pr


# ---------------------------------------------------------------------------------------------
# The producer
# ---------------------------------------------------------------------------------------------

def hermite(c, P):
    """A Hermite part h with c_r polynomial; None if none exists (a finite residue)."""
    num, den = sp.fraction(cancel(c))
    E = sp.Integer(1)
    for q, k in sp.factor_list(den)[1]:
        E *= q ** (k if sp.rem(P, q, x) == 0 else k - 1)
    E = sp.expand(E)
    if sp.degree(E, x) <= 0:
        return sp.Integer(0)
    deg_n = int(max(sp.degree(num, x), 0) + sp.degree(den, x) + sp.degree(P, x) + 2)
    cs = sp.symbols(f"n0:{deg_n + 1}")
    nn = sum(ci * x ** i for i, ci in enumerate(cs))
    h = nn / E
    cr = sp.together(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)
    N, D = sp.fraction(cr)
    r = sp.Poly(sp.rem(sp.expand(N), sp.expand(D), x), x)
    sol = sp.solve(r.coeffs(), cs, dict=True)
    if not sol:
        return None
    s = {ci: sol[0].get(ci, 0) for ci in cs}
    return cancel(h.subs(s).subs({ci: 0 for ci in cs}))


def res_inf_q(P, cr):
    """The residue at infinity of cr dx/y up to ±1/sqrt(lc) (Lean's `resInfQ`), by SymPy's own
    series (independent of the Lean recursions); 0 for deg P odd."""
    d = int(sp.degree(P, x))
    if d % 2 == 1 or cr == 0:
        return sp.Integer(0)
    m = d // 2
    lc = sp.Poly(P, x).LC()
    u = sp.Symbol("u")
    nmax = int(sp.degree(cr, x)) + 3
    e = sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u) / lc - 1))
    tau = sp.series((1 + e) ** sp.Rational(-1, 2), u, 0, nmax).removeO()
    cp = sp.Poly(cr, x)
    tot = 0
    for i in range(cp.degree() + 1):
        if m <= i + 1:
            tot += cp.coeff_monomial(x ** i) * tau.coeff(u, i + 1 - m)
    return sp.nsimplify(tot)


def expected(pr, c, cr):
    """The answer the run should give with this certificate."""
    if res_inf_q(pr.P, cr) != 0:
        return "refused Risch.Hyp.HypRefuse.residueAtInfinity"
    return "integral" if c.lin[0] == "sol" else "notElementary"


def cr_of(B, P, h):
    """Lean's `crOf`: (B - (h' + h P'/(2P))) P."""
    return cancel((B - (sp.diff(h, x) + h * sp.diff(P, x) / (2 * P))) * P)


def lin_witness(P, cr):
    """('sol', b) or ('incons', λ) for 2P b' + P' b = 2 c_r, deg b <= deg c_r + 1 - deg P."""
    d = int(sp.degree(P, x))
    if cr == 0:
        return "sol", sp.Integer(0)
    dc = int(sp.degree(cr, x))
    N = dc + 1 - d
    rhs = sp.Poly(2 * cr, x)
    if N >= 0:
        bs = sp.symbols(f"b0:{N + 1}")
        b = sum(bi * x ** i for i, bi in enumerate(bs))
        eq = sp.Poly(sp.expand(2 * P * sp.diff(b, x) + sp.diff(P, x) * b - 2 * cr), x)
        sol = sp.solve(eq.coeffs(), bs, dict=True)
        if sol:
            return "sol", sp.expand(b.subs(sol[0]).subs({bi: 0 for bi in bs}))
    # inconsistency vector: λ with λ·col_j = 0 (j <= N) and λ·rhs != 0
    rows = max(dc, (N if N >= 0 else 0) + d - 1, 0) + 1
    cols = []
    for j in range(N + 1):
        col = sp.Poly(sp.expand(2 * P * sp.diff(x ** j, x) + sp.diff(P, x) * x ** j), x)
        cols.append([col.coeff_monomial(x ** i) for i in range(rows)])
    r = [rhs.coeff_monomial(x ** i) for i in range(rows)]
    if not cols:
        k = next(i for i in range(rows) if r[i] != 0)
        return "incons", [Fraction(1) if i == k else Fraction(0) for i in range(k + 1)]
    M = sp.Matrix(cols)                       # (N+1) x rows; λ in the null space of M
    for v in M.nullspace():
        dot = sum(v[i] * r[i] for i in range(rows))
        if dot != 0:
            lam = [Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in list(v)]
            while lam and lam[-1] == 0:
                lam.pop()
            return "incons", lam
    raise Refuse("producer: neither a solution nor an inconsistency vector (a bug)")


class Cert:
    def __init__(self, s, t, h, lin):
        self.s, self.t, self.h, self.lin = s, t, h, lin


def produce(pr: Problem):
    """The certificate, or Refuse with the producer's reason (the run would refuse too)."""
    P = pr.P
    s, t, g = sp.gcdex(sp.Poly(P, x), sp.Poly(sp.diff(P, x), x))
    if g.as_expr() != 1:
        raise Refuse("producer: P not squarefree")
    c = cancel(pr.B * P)
    h = hermite(c, P)
    if h is None:
        raise Refuse("producer: no Hermite part (a nonzero finite residue: stage 2b)")
    cr = cr_of(pr.B, P, h)
    if sp.fraction(cr)[1].free_symbols:
        raise Refuse("producer: remainder not a polynomial (a nonzero finite residue)")
    lin = lin_witness(P, cr)
    return Cert(s.as_expr(), t.as_expr(), h, lin), cr


# ---------------------------------------------------------------------------------------------
# Lean text
# ---------------------------------------------------------------------------------------------

def lean_poly(p) -> str:
    P = sp.Poly(sp.expand(p), x)
    terms = []
    for (e,), c in P.terms():
        c = Rational(c)
        cs = f"({c.p}/{c.q} : Lvl 0)" if c.q != 1 else f"({c.p} : Lvl 0)"
        terms.append(cs if e == 0 else f"{cs} * X ^ {e}")
    return " + ".join(terms) if terms else "(0 : Lvl 0)"


def lean_lvl(e) -> str:
    num, den = sp.fraction(cancel(e))
    if den == 1:
        return f"({lean_poly(num)})"
    return f"(({lean_poly(num)}) / ({lean_poly(den)}))"


def lean_q(q: Fraction) -> str:
    return f"({q.numerator}/{q.denominator} : ℚ)" if q.denominator != 1 else f"({q.numerator} : ℚ)"


def lean_input(pr: Problem) -> str:
    return (f"⟨{lean_lvl(pr.P)}, {g0.xy_lean(pr.src_f)}, {lean_lvl(pr.A)}, "
            f"{lean_lvl(pr.B)}⟩")


def lean_cert(c: Cert) -> str:
    kind, w = c.lin
    lin = f".sol {lean_lvl(w)}" if kind == "sol" else \
        ".incons [" + ", ".join(lean_q(q) for q in w) + "]"
    return f"⟨{lean_lvl(c.s)}, {lean_lvl(c.t)}, {lean_lvl(c.h)}, {lin}⟩"


LEAN_HEADER = """import Risch

/-! Generated by scripts/run_hypcorpus.py (ADR 0011 S4); do not edit by hand. -/

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def hkind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def hrun (inp : HypInput) (c : HypCert) : String := hkind (rischHyp (fun _ => some c) inp)
"""
