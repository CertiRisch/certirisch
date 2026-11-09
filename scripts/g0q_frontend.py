"""ADR 0009, stage S3: the G0-Q front end (untrusted).

From a SymPy integrand f(x) with one radical y = a^(1/n), produce a `G0Input` (the radical, the
source `XYExpr`s, the coordinate, the stored v1 tower and integrand in t) and a certificate
(X(t), Y(t)), written as Lean text. Nothing here is trusted: Lean's `checkParam` and `checkSrc`
check the certificate and the stored problem; the translation SymPy -> (n, a, src) is covered by
the front-end rules of ADR 0009 ("What changes for users"), implemented here.

The input is parsed **unevaluated** (`parse`: `evaluate=False`), so SymPy's automatic rewriting
at construction (`(2*x)**(1/3)` -> `2**(1/3)*x**(1/3)`, `sqrt(x)*x**(1/3)` -> `x**(5/6)`) is not
applied: rules 1 and 3 see the expression as the user wrote it, and the cross-check's reference
is that unevaluated tree, evaluated node by node (`_sym_num`). Rewriting already done before the
text reaches the front end (e.g. by whoever printed it from an evaluated SymPy object) is outside
its reach (ADR 0009, residual risks).

  1. One radical, stated syntactically: every radical subterm is Pow(a, k/n) with the same base
     expression a (structural equality of the unevaluated SymPy trees), the same
     n, and k an integer. It becomes y^k (principal branches: a^(k/n) = (a^(1/n))^k). Anything
     else is refused. Normalizing a (a = s^n * a0) is applied once, to y, inside the coordinate
     and the certificate, never to a subterm.
  2. Never rewrite a step's argument: each exp/log subterm becomes a step whose source argument
     is the translated SymPy argument, and whose stored argument is that argument written in t
     (x -> X(t), y -> Y(t)), simplified only as a rational function.
  3. Numerical cross-check: the SymPy integrand against the source XYExpr (y := principal
     a^(1/n), each step its principal exp/log), and each step argument against its SymPy
     original, at seeded random points on x > 0, on x < 0 and in the complex plane. Refuse on
     mismatch.
     ADR 0010 extends it with θ₀ (`crosscheck(..., theta0=...)`, used by
     scripts/g0q_sub_frontend.py): step 0 is θ₀, evaluated as its principal value, and the
     radicand is read in θ₀; nothing else changes.

Parametrization (S3's scope):
  * n = 2: the radicand's squarefree part (of p*q, a = p/q) has degree 1 or 2; for degree 2 a
    rational point at infinity (leading coefficient a square) or one found by a small search.
  * n >= 3: a = c * s^n * u^r with u linear or a ratio of linears (two rational branch points)
    and gcd(r, n) = 1.
Everything else is a refusal (`noCertificate`), with a reason.

Usage as a module: `translate(f) -> Problem` (raises Refuse), `Problem.lean_input()`,
`Problem.lean_cert()`, `crosscheck(...)`. Self-test: scripts/test_g0q_frontend.py.
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field
from fractions import Fraction

import mpmath
import sympy as sp
from sympy import Add, Integer, Mul, Pow, Rational, Symbol, cancel, exp, log

x = Symbol("x")
t = Symbol("t")


class Refuse(Exception):
    """The front end refuses the input (G0-Q's `noCertificate`, or a front-end rule)."""


# ---------------------------------------------------------------------------------------------
# XYExpr, as tuples: ("x",), ("y",), ("gen", i), ("rat", Fraction), ("add", a, b), ("neg", a),
# ("mul", a, b), ("inv", a), ("pow", a, k)
# ---------------------------------------------------------------------------------------------

def xy_lean(e) -> str:
    tag = e[0]
    if tag == "x":
        return ".x"
    if tag == "y":
        return ".y"
    if tag == "gen":
        return f"(.gen {e[1]})"
    if tag == "rat":
        q = e[1]
        return f"(.rat ({q.numerator}/{q.denominator} : ℚ))" if q.denominator != 1 else \
            f"(.rat ({q.numerator} : ℚ))"
    if tag in ("add", "mul"):
        return f"(.{tag} {xy_lean(e[1])} {xy_lean(e[2])})"
    if tag in ("neg", "inv"):
        return f"(.{tag} {xy_lean(e[1])})"
    if tag == "pow":
        return f"(.pow {xy_lean(e[1])} {e[2]})"
    raise ValueError(e)


def xy_eval(e, xv, yv, th):
    """The value of an XYExpr (XYExpr.eval), numerically."""
    tag = e[0]
    if tag == "x":
        return xv
    if tag == "y":
        return yv
    if tag == "gen":
        return th[e[1]]
    if tag == "rat":
        return mpmath.mpf(e[1].numerator) / e[1].denominator
    if tag == "add":
        return xy_eval(e[1], xv, yv, th) + xy_eval(e[2], xv, yv, th)
    if tag == "neg":
        return -xy_eval(e[1], xv, yv, th)
    if tag == "mul":
        return xy_eval(e[1], xv, yv, th) * xy_eval(e[2], xv, yv, th)
    if tag == "inv":
        v = xy_eval(e[1], xv, yv, th)
        if v == 0:
            raise ZeroDivisionError
        return 1 / v
    if tag == "pow":
        return xy_eval(e[1], xv, yv, th) ** e[2]
    raise ValueError(e)


def xy_sym(e, X, Y, gens):
    """`toT` in SymPy: the expression written in t; None on an inverse of zero."""
    tag = e[0]
    if tag == "x":
        return X
    if tag == "y":
        return Y
    if tag == "gen":
        return gens[e[1]] if e[1] < len(gens) else None
    if tag == "rat":
        return Rational(e[1].numerator, e[1].denominator)
    if tag in ("add", "mul"):
        a, b = xy_sym(e[1], X, Y, gens), xy_sym(e[2], X, Y, gens)
        if a is None or b is None:
            return None
        return cancel(a + b) if tag == "add" else cancel(a * b)
    if tag == "neg":
        a = xy_sym(e[1], X, Y, gens)
        return None if a is None else -a
    if tag == "inv":
        a = xy_sym(e[1], X, Y, gens)
        if a is None or cancel(a) == 0:
            return None
        return cancel(1 / a)
    if tag == "pow":
        a = xy_sym(e[1], X, Y, gens)
        return None if a is None else cancel(a ** e[2])
    raise ValueError(e)


# ---------------------------------------------------------------------------------------------
# Rule 1 and the translation SymPy -> source
# ---------------------------------------------------------------------------------------------

def parse(text: str):
    """The user's input, **unevaluated** (`evaluate=False`): SymPy's automatic rewriting at
    construction (e.g. `(2*x)**(1/3)` -> `2**(1/3)*x**(1/3)`, `sqrt(x)*x**(1/3)` -> `x**(5/6)`) is
    not applied, so rule 1 and the cross-check see the expression as written."""
    with sp.evaluate(False):
        return sp.parse_expr(text, local_dict={"x": x}, evaluate=False)


def _const(e):
    """The value of a constant subtree with no radical, exp or log (a rational), else None."""
    if e.free_symbols or e.has(exp, log):
        return None
    if any(_is_radical(s) for s in sp.preorder_traversal(e)):
        return None
    with sp.evaluate(True):
        v = e.doit()
    return v if v.is_Rational else None


def _exp_value(e):
    """A power's exponent, if it is a constant rational (evaluated as a number)."""
    if e.free_symbols or e.has(exp, log):
        return None
    with sp.evaluate(True):
        v = e.doit()
    return v if v.is_Rational else None


def _is_radical(e) -> bool:
    if not isinstance(e, Pow):
        return False
    v = _exp_value(e.exp)
    return v is not None and not v.is_Integer


def _is_ratfun_x(e) -> bool:
    """A rational function of x with rational coefficients, built from +, *, integer powers."""
    if e == x or _const(e) is not None:
        return True
    if isinstance(e, (Add, Mul)):
        return all(_is_ratfun_x(a) for a in e.args)
    if isinstance(e, Pow):
        v = _exp_value(e.exp)
        return v is not None and v.is_Integer and _is_ratfun_x(e.base)
    return False


def find_radical(f):
    """Rule 1, on the unevaluated tree: the radical's base expression and index; refuse two of
    either. Bases are compared structurally, as written."""
    rads = [s for s in sp.preorder_traversal(f) if _is_radical(s)]
    if not rads:
        raise Refuse("no radical (a v1 problem)")
    bases = {r.base for r in rads}
    if len(bases) != 1:
        raise Refuse(f"rule 1: two radicands {sorted(map(str, bases))}")
    ns = {_exp_value(r.exp).q for r in rads}
    if len(ns) != 1:
        raise Refuse(f"rule 1: two indices {sorted(ns)}")
    a = rads[0].base
    if not _is_ratfun_x(a):
        raise Refuse(f"rule 1: radicand {a} is not a rational function of x")
    with sp.evaluate(True):
        a_val = cancel(a.doit())
    return a, a_val, ns.pop()


class _Translator:
    def __init__(self, a, n):
        self.a, self.n = a, n          # a: the radicand as written (unevaluated)
        self.steps: list[tuple[str, tuple]] = []   # (kind, source arg)
        self.step_sym: list = []                   # the SymPy exp/log node of each step
        self.index: dict = {}

    def rat(self, q):
        return ("rat", Fraction(int(q.p), int(q.q)))

    def go(self, e):
        if e == x:
            return ("x",)
        c = _const(e)
        if c is not None:
            return self.rat(c)
        if isinstance(e, Add):
            args = [self.go(a) for a in e.args]
            out = args[0]
            for b in args[1:]:
                out = ("add", out, b)
            return out
        if isinstance(e, Mul):
            args = [self.go(a) for a in e.args]
            out = args[0]
            for b in args[1:]:
                out = ("mul", out, b)
            return out
        if isinstance(e, Pow):
            if _is_radical(e):
                v = _exp_value(e.exp)
                if e.base != self.a or v.q != self.n:
                    raise Refuse("rule 1")   # find_radical excludes this
                k = int(v.p)
                if k == 0:
                    return ("rat", Fraction(1))
                body = ("y",) if abs(k) == 1 else ("pow", ("y",), abs(k))
                return body if k > 0 else ("inv", body)
            v = _exp_value(e.exp)
            if v is None or not v.is_Integer:
                raise Refuse(f"unsupported power {e} (not a radical, not an integer power)")
            k = int(v)
            b = self.go(e.base)
            if k == 0:
                return ("rat", Fraction(1))
            body = b if abs(k) == 1 else ("pow", b, abs(k))
            return body if k > 0 else ("inv", body)
        if isinstance(e, (exp, log)):
            if e in self.index:
                return ("gen", self.index[e])
            arg = self.go(e.args[0])          # inner steps first
            i = len(self.steps)
            self.steps.append(("exp" if isinstance(e, exp) else "log", arg))
            self.step_sym.append(e)
            self.index[e] = i
            return ("gen", i)
        raise Refuse(f"unsupported subterm {e} ({type(e).__name__})")


# ---------------------------------------------------------------------------------------------
# Parametrization
# ---------------------------------------------------------------------------------------------

def _sq_int(N: int):
    """N = k^2 * N0 with N0 squarefree (N > 0)."""
    fac = sp.factorint(N)
    k, N0 = 1, 1
    for p, e in fac.items():
        k *= p ** (e // 2)
        N0 *= p ** (e % 2)
    return k, N0


def _rat_sqrt(q):
    """The nonnegative rational square root of a rational, or None."""
    q = Rational(q)
    if q < 0:
        return None
    r = sp.sqrt(q)
    return r if r.is_Rational else None


def parametrize(n: int, a):
    """(coord, X, Y): coord a list of rational functions of x, X and Y of t; or Refuse."""
    a = cancel(sp.sympify(a))
    if a == 0:
        raise Refuse("zero radicand")
    if n == 2:
        return _param2(a)
    if n >= 3:
        return _param_n(n, a)
    raise Refuse(f"index {n}")


def _param2(a):
    p, q = sp.fraction(a)
    P = sp.Poly(sp.expand(p * q), x)
    c, facs = P.factor_list()
    c = Rational(c)
    s, r = Integer(1), Integer(1)
    for f, e in facs:
        fe = f.as_expr()
        s *= fe ** (e // 2)
        r *= fe ** (e % 2)
    # constant: c = sign * num / den = sign * (num * den) / den^2
    sign = 1 if c > 0 else -1
    k, N0 = _sq_int(abs(int(c.p)) * int(c.q))
    s = s * Rational(k, int(c.q))
    r = sp.expand(r * sign * N0)
    R = sp.Poly(r, x)
    d = R.degree()
    # z^2 = r, y = s z / q
    if d <= 0:
        raise Refuse("constant radicand up to squares (no transcendental y)")
    if d == 1:
        alpha, beta = [Rational(v) for v in R.all_coeffs()]
        X = (t ** 2 - beta) / alpha
        Z = t
        coord = [Integer(0), cancel(q / s)]
    elif d == 2:
        alpha, beta, gamma = [Rational(v) for v in R.all_coeffs()]
        s0 = _rat_sqrt(alpha)
        if s0 is not None:
            # t = z - s0 x
            X = (gamma - t ** 2) / (2 * s0 * t - beta)
            Z = t + s0 * X
            coord = [cancel(-s0 * x), cancel(q / s)]
        else:
            pt = _conic_point(R)
            if pt is None:
                raise Refuse("conic: no rational point found")
            x0, z0 = pt
            dr = sp.diff(r, x).subs(x, x0)
            u = (dr - 2 * z0 * t) / (t ** 2 - alpha)
            X = x0 + u
            Z = z0 + t * u
            coord = [cancel(-z0 / (x - x0)), cancel(q / (s * (x - x0)))]
    else:
        raise Refuse(f"squarefree part of degree {d} (genus > 0)")
    X = cancel(X)
    Y = cancel((s / q).subs(x, X) * Z)
    return coord, X, Y


def _conic_point(R, bound=12):
    """A rational x0 with R(x0) a rational square, by a small search."""
    cands = sorted({Fraction(a, b) for b in range(1, bound + 1) for a in range(-bound * b, bound * b + 1)},
                   key=lambda f: (abs(f.numerator) + f.denominator, f))
    for f in cands:
        x0 = Rational(f.numerator, f.denominator)
        z0 = _rat_sqrt(R.eval(x0))
        if z0 is not None:
            return x0, z0
    return None


def _param_n(n, a):
    p, q = sp.fraction(a)
    cp, fp = sp.Poly(p, x).factor_list()
    cq, fq = sp.Poly(q, x).factor_list()
    c = Rational(cp) / Rational(cq)
    exps = [(f.as_expr(), e) for f, e in fp] + [(f.as_expr(), -e) for f, e in fq]
    s = Integer(1)
    res = []
    for f, e in exps:
        d, r = divmod(e, n)
        s *= f ** d
        if r:
            res.append((f, r))
    for f, _ in res:
        if sp.Poly(f, x).degree() != 1:
            raise Refuse(f"index {n}: a branch factor of degree > 1 ({f})")
    if len(res) == 1:
        (L1, r), = res
        u = L1
    elif len(res) == 2:
        (L1, r1), (L2, r2) = res
        if (r1 + r2) % n:
            raise Refuse(f"index {n}: three or more branch points")
        r = r1
        u = L1 / L2
        s *= L2 ** ((r1 + r2) // n)
    else:
        raise Refuse(f"index {n}: {len(res)} finite branch factors")
    if sp.gcd(r, n) != 1:
        raise Refuse(f"index {n}: gcd(r, n) = {sp.gcd(r, n)} (reducible or not genus 0)")
    e = pow(r, -1, n)
    m = (e * r - 1) // n
    # y = s * y0, y0^n = c u^r; w = y0^e / u^m, w^n = c^e u; y0 = w^r / c^m
    U = t ** n / c ** e
    xs = sp.solve(sp.Eq(u, sp.Symbol("U")), x)
    if len(xs) != 1:
        raise Refuse("index n: u is not invertible")
    X = cancel(xs[0].subs(sp.Symbol("U"), U))
    Y = cancel(s.subs(x, X) * t ** r / c ** m)
    coord = [Integer(0)] * (e + 1)
    coord[e] = cancel(1 / (s ** e * u ** m))
    return coord, X, Y


def degX(X):
    num, den = sp.fraction(cancel(X))
    return max(sp.Poly(num, t).degree(), sp.Poly(den, t).degree())


def check_param(n, a, coord, X, Y) -> bool:
    """The Python mirror of `checkParam` (untrusted; Lean checks again)."""
    if n < 1:
        return False
    if cancel(Y ** n - sp.sympify(a).subs(x, X)) != 0:
        return False
    if cancel(sum(cancel(ci.subs(x, X)) * Y ** i for i, ci in enumerate(coord)) - t) != 0:
        return False
    return degX(X) == n


# ---------------------------------------------------------------------------------------------
# The problem
# ---------------------------------------------------------------------------------------------

@dataclass
class Problem:
    f: object                     # the SymPy integrand
    n: int
    a: object                     # the radicand (SymPy, in x)
    coord: list
    X: object
    Y: object
    steps: list                   # (kind, source XYExpr)
    step_sym: list                # SymPy exp/log nodes
    src_f: tuple
    stored_args: list = field(default_factory=list)   # SymPy, in t and th_j
    stored_f: object = None
    gens: list = field(default_factory=list)

    @property
    def m(self):
        return len(self.steps)

    def lean_input(self, name: str) -> str:
        steps = ", ".join(f"⟨.{k}, {xy_lean(e)}⟩" for k, e in self.steps)
        tower = "Tower.base"
        for i, ((k, _), u) in enumerate(zip(self.steps, self.stored_args)):
            lu = lean_lvl(u, i, self.gens)
            tower = f"({tower}.snoc (.exp ({lu})))" if k == "exp" else \
                f"({tower}.snoc (.log ({lu}) (by decide +kernel)))"
        coord = ", ".join(lean_lvl(cancel(c.subs(x, t)), 0, []) for c in self.coord)
        return (f"def {name} : G0Input :=\n"
                f"  {{ n := {self.n}, a := {lean_lvl(cancel(sp.sympify(self.a).subs(x, t)), 0, [])},\n"
                f"    coord := [{coord}],\n"
                f"    src := ⟨[{steps}], {xy_lean(self.src_f)}⟩,\n"
                f"    m := {self.m}, T := {tower},\n"
                f"    f := {lean_lvl(self.stored_f, self.m, self.gens)} }}\n")

    def lean_cert(self) -> str:
        return f"⟨{lean_lvl(self.X, 0, [])}, {lean_lvl(self.Y, 0, [])}⟩"


def translate(f, *, check=True) -> Problem:
    """The user's integrand (a string, parsed unevaluated by `parse`, or an already built SymPy
    tree, used as is) -> Problem; raises Refuse. `check=False` skips the cross-check."""
    if isinstance(f, str):
        f = parse(f)
    a_tree, a, n = find_radical(f)
    tr = _Translator(a_tree, n)
    src_f = tr.go(f)
    coord, X, Y = parametrize(n, a)
    if not check_param(n, a, coord, X, Y):
        raise Refuse("internal: the parametrization fails checkParam")
    P = Problem(f, n, a, coord, X, Y, tr.steps, tr.step_sym, src_f)
    store(P)
    if check:
        crosscheck(P)
    return P


def store(P: Problem):
    """The stored problem: each source expression written in t (rule 2: no other rewriting)."""
    P.gens = [Symbol(f"th{j}") for j in range(P.m)]
    P.stored_args = []
    for i, (_, e) in enumerate(P.steps):
        v = xy_sym(e, P.X, P.Y, P.gens[:i])
        if v is None:
            raise Refuse(f"step {i}: an inverse of zero, or a later generator")
        P.stored_args.append(v)
    v = xy_sym(P.src_f, P.X, P.Y, P.gens)
    if v is None:
        raise Refuse("integrand: an inverse of zero")
    P.stored_f = v


# ---------------------------------------------------------------------------------------------
# Rule 3: the numerical cross-check
# ---------------------------------------------------------------------------------------------

def sample_points(seed=20261109, per_region=4):
    rng = random.Random(seed)
    pts = []
    for _ in range(per_region):
        pts.append(mpmath.mpf(rng.uniform(0.2, 4.0)))
    for _ in range(per_region):
        pts.append(mpmath.mpf(-rng.uniform(0.2, 4.0)))
    for _ in range(per_region):
        pts.append(mpmath.mpc(rng.uniform(-3, 3), rng.choice([-1, 1]) * rng.uniform(0.3, 3)))
    return pts


def _close(u, v):
    return abs(u - v) <= mpmath.mpf(10) ** -20 * max(1, abs(u), abs(v))


def _sym_num(e, xv):
    """A SymPy tree of x at a point, evaluated **as written** with mpmath (40 digits): each node
    in turn, principal branches for non-integer powers and for log."""
    if e == x:
        return xv
    if e.is_Number:
        if e.is_Integer:
            return mpmath.mpf(int(e))
        if e.is_Rational:
            return mpmath.mpf(int(e.p)) / int(e.q)
        raise ValueError(f"non-rational number {e}")
    if isinstance(e, Add):
        v = mpmath.mpf(0)
        for a in e.args:
            v = v + _sym_num(a, xv)
        return v
    if isinstance(e, Mul):
        v = mpmath.mpf(1)
        for a in e.args:
            v = v * _sym_num(a, xv)
        return v
    if isinstance(e, Pow):
        b = _sym_num(e.base, xv)
        k = _exp_value(e.exp)
        if k is not None and k.is_Integer:
            if b == 0 and k < 0:
                raise ZeroDivisionError
            return b ** int(k)
        ev = _sym_num(e.exp, xv)
        if b == 0:
            raise ZeroDivisionError
        return mpmath.power(b, ev)          # principal: exp(ev * log b)
    if isinstance(e, exp):
        return mpmath.exp(_sym_num(e.args[0], xv))
    if isinstance(e, log):
        a = _sym_num(e.args[0], xv)
        if a == 0:
            raise ZeroDivisionError
        return mpmath.log(a)
    raise ValueError(f"cannot evaluate {e}")


def crosscheck(P: Problem, pts=None, min_ok=8, theta0=None):
    """Rule 3. Refuse unless the source agrees with SymPy at the sample points: the integrand,
    and each step argument with its SymPy original.

    `theta0` (ADR 0010, Decision 4: rule 3 extended with θ₀): a function x ↦ the principal value
    of θ₀ (`exp(q·x)` or `log x`). Then the radicand `P.a` is a rational function of θ₀ (written
    in the variable x), evaluated at θ₀'s value; step 0 is θ₀, evaluated as that principal value,
    and its argument is not compared (it may have no SymPy original; Lean's `checkSrcS` checks it).
    Everything else is as above: the same points, every later step argument and the integrand
    compared with their SymPy originals, the steps evaluated from the source's own arguments."""
    mpmath.mp.dps = 40
    pts = pts or sample_points()
    ok = 0
    for xv in pts:
        try:
            th = [] if theta0 is None else [theta0(xv)]
            at = xv if theta0 is None else th[0]
            yv = mpmath.power(_eval_ratfun(P.a, at), mpmath.mpf(1) / P.n)   # principal
            for i, (kind, e) in enumerate(P.steps):
                if theta0 is not None and i == 0:
                    continue
                u = xy_eval(e, xv, yv, th)
                u0 = _sym_num(P.step_sym[i].args[0], xv)
                if not _close(u, u0):
                    raise Refuse(f"rule 3: step {i}'s argument differs from its SymPy original "
                                 f"at x = {mpmath.nstr(xv, 6)}")
                th.append(mpmath.exp(u) if kind == "exp" else mpmath.log(u))
            fv = xy_eval(P.src_f, xv, yv, th)
            f0 = _sym_num(P.f, xv)
        except (ZeroDivisionError, ValueError):
            continue
        if not _close(fv, f0):
            raise Refuse(f"rule 3: the source integrand differs from SymPy's at "
                         f"x = {mpmath.nstr(xv, 6)}")
        ok += 1
    if ok < min_ok:
        raise Refuse(f"rule 3: only {ok} usable sample points")


def _eval_ratfun(a, xv):
    return _sym_num(cancel(sp.sympify(a)), xv)


# ---------------------------------------------------------------------------------------------
# Lean text for level elements
# ---------------------------------------------------------------------------------------------

def _lean_q(c, k) -> str:
    c = Rational(c)
    return f"qq {k} ({c.p}/{c.q})" if c.q != 1 else f"qq {k} ({c.p})"


def _lean_poly(p, k, gens) -> str:
    syms = [t] + gens[:k]
    P = sp.Poly(p, *syms)
    terms = []
    for mon, c in P.terms():
        parts = [_lean_q(c, k)]
        for s, e in zip(syms, mon):
            if e == 0:
                continue
            name = f"tl {k}" if s == t else f"th {k} {gens.index(s)}"
            parts.append(f"({name}) ^ {e}" if e > 1 else f"({name})")
        terms.append(" * ".join(parts))
    return " + ".join(f"({s})" for s in terms) if terms else f"qq {k} 0"


def lean_lvl(e, k: int, gens) -> str:
    """A rational function of t and th_0..th_{k-1}, as a Lean term of type `Lvl k`."""
    num, den = sp.fraction(cancel(e))
    ln = _lean_poly(num, k, gens)
    if den == 1:
        return ln
    return f"({ln}) / ({_lean_poly(den, k, gens)})"


LEAN_HEADER = """import Risch

open Risch Risch.Run Risch.G0

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- The generator `θ_j` at level `k` (0 if `j ≥ k`; never used so). -/
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)

def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"
"""
