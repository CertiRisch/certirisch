"""ADR 0010, stage S4: the front end for G0-Q through the substitution (untrusted).

From a SymPy integrand f(x) with one radical y = a^(1/n) whose radicand is a rational function of
one first step θ₀ = exp(q·x) or θ₀ = log x, produce a `SubInput` (the radical in θ₀, the source
`XYExpr`s with `gen 0` = θ₀, the coordinate, the substitution's kind, the stored v1 tower and
integrand in t) and a certificate (X(t), Y(t)), written as Lean text. Nothing here is trusted:
Lean's `checkParamS` and `checkSrcS` check the certificate and the stored problem (ADR 0010, E2,
E3); the translation SymPy -> (kind, n, a, src) is covered by the front-end rules, implemented here
on top of ADR 0009's front end (`scripts/g0q_frontend.py`):

  1. One radical (ADR 0009's rule 1, syntactic): every radical subterm is Pow(a, k/n) with the
     same base expression a as written and the same n; it becomes y^k.
  2′. **The one exception to ADR 0009's rule 2** (ADR 0010, Decision 4): in the integrand, in
     every step argument and in the radicand, exp(r·x) with r/q ∈ ℤ is written θ₀^(r/q), and (log
     case) log x is written θ₀. Nothing else is rewritten: every other exp/log subterm is a step
     whose stored argument is its source argument written in t (rule 2).
  3. ADR 0009's numerical cross-check as signed off (`g0q_frontend.crosscheck`), extended with θ₀
     (its `theta0` argument): 12 seeded points (4 on x > 0, 4 on x < 0, 4 complex), the integrand
     and each step argument i ≥ 1 compared with their SymPy originals; step 0 is θ₀, evaluated as
     the principal exp(q·x) or log x (the step-0 evaluation rule).

The choice of θ₀ (ADR 0010, "What changes for users"): the log case if the radicand contains
log x, else θ₀ = exp(q·x) with q = 1/k, k the least common denominator of the r in every
exp(r·x) of the input. The stored tower is ℚ(t), then x's step inverted (log X(t) for exp(q·x),
with x ↦ z/q; exp X(t) for log x, with x ↦ z), then the source's steps 1, 2, ….

Refusals (never a crash; ADR 0010 review R5): a radicand with no exp/log (that is ADR 0009's
input), with both, with x outside θ₀, or with an exp whose argument is not r·x (a constant inside,
as in exp(x + 1)), or log of anything but x; an exponent r/q that is not an integer; everything
ADR 0009's rules and parametrization refuse.

Usage as a module: `translate_sub(f) -> SubProblem` (raises Refuse), `SubProblem.lean_input()`,
`SubProblem.lean_cert()`, `crosscheck_sub(P)`. Self-test: scripts/test_g0q_sub_frontend.py.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from math import lcm

import mpmath
import sympy as sp
from sympy import Rational, Symbol, cancel

import g0q_frontend as G
from g0q_frontend import Refuse

x, t = G.x, G.t
u = Symbol("u")          # θ₀, the radicand's variable


def lin_coeff(arg):
    """r if the (unevaluated) argument is r·x with r a nonzero rational, else None."""
    if arg.has(sp.exp, sp.log) or arg.free_symbols != {x}:
        return None
    with sp.evaluate(True):
        r = cancel(arg.doit() / x)
    if not r.is_Rational or r == 0:
        return None
    return r


def _is_logx(e) -> bool:
    return isinstance(e, sp.log) and e.args[0] == x


def find_radical_sub(f):
    """Rule 1 (syntactic): the radical's base expression and index; refuse two of either."""
    rads = [s for s in sp.preorder_traversal(f) if G._is_radical(s)]
    if not rads:
        raise Refuse("no radical (a v1 problem)")
    bases = {r.base for r in rads}
    if len(bases) != 1:
        raise Refuse(f"rule 1: two radicands {sorted(map(str, bases))}")
    ns = {G._exp_value(r.exp).q for r in rads}
    if len(ns) != 1:
        raise Refuse(f"rule 1: two indices {sorted(ns)}")
    return rads[0].base, int(ns.pop())


def choose_theta0(f, a_tree):
    """(kind, q): the log case if the radicand has log, else exp(q·x), q = 1/lcm of the
    denominators of every r in exp(r·x) of the input."""
    has_exp = a_tree.has(sp.exp)
    has_log = a_tree.has(sp.log)
    if not has_exp and not has_log:
        raise Refuse("the radicand has no exp or log: ADR 0009's input (rischG0With)")
    if has_exp and has_log:
        raise Refuse("the radicand has both exp and log")
    if has_log:
        return "log", None
    rs = [lin_coeff(e.args[0]) for e in sp.preorder_traversal(f) if isinstance(e, sp.exp)]
    rs = [r for r in rs if r is not None]
    if not rs:
        raise Refuse("rule 2′: no exp(r·x) in the input")
    return "exp", Rational(1, lcm(*[int(r.q) for r in rs]))


def theta_power(r, q):
    """k = r/q, which must be a nonzero integer (rule 2′)."""
    k = r / q
    if not k.is_Integer or k == 0:
        raise Refuse(f"rule 2′: exp({r}·x) is not an integer power of θ₀ = exp({q}·x)")
    return int(k)


def radicand_in_theta(a_tree, kind, q):
    """The radicand as a rational function of θ₀ (in the variable u); refuse otherwise."""
    rep = {}
    for s in sp.preorder_traversal(a_tree):
        if isinstance(s, sp.exp):
            if kind != "exp":
                raise Refuse(f"rule 2′: radicand node {s} (log case)")
            r = lin_coeff(s.args[0])
            if r is None:
                raise Refuse(f"rule 2′: radicand node {s} is not exp(r·x)")
            with sp.evaluate(True):
                rep[s] = u ** theta_power(r, q)
        elif isinstance(s, sp.log):
            if kind != "log" or not _is_logx(s):
                raise Refuse(f"rule 2′: radicand node {s} is not log x")
            rep[s] = u
    b = a_tree.xreplace(rep)
    with sp.evaluate(True):
        b = cancel(b.doit())
    if b.free_symbols - {u} or b.has(sp.exp, sp.log):
        raise Refuse(f"the radicand is not a rational function of θ₀ ({b})")
    if u not in b.free_symbols:
        raise Refuse("the radicand is constant in θ₀")
    return b


class SubTranslator(G._Translator):
    """ADR 0009's translator (rules 1 and 2) with rule 2′; step 0 is θ₀."""

    def __init__(self, a, n, kind, q):
        super().__init__(a, n)
        self.kind, self.q = kind, q
        self.steps = [None]          # step 0 is θ₀, filled in by translate_sub
        self.step_sym = [None]       # θ₀ may have no SymPy original

    def g0pow(self, k):
        body = ("gen", 0) if abs(k) == 1 else ("pow", ("gen", 0), abs(k))
        return body if k > 0 else ("inv", body)

    def go(self, e):
        if self.kind == "exp" and isinstance(e, sp.exp):
            r = lin_coeff(e.args[0])
            if r is not None:
                return self.g0pow(theta_power(r, self.q))
        if self.kind == "log" and _is_logx(e):
            return ("gen", 0)
        return super().go(e)


@dataclass
class SubProblem:
    f: object                     # the SymPy integrand (unevaluated)
    n: int
    a: object                     # the radicand, a rational function of θ₀ written in x (as u)
    kind: str                     # "exp" or "log"
    q: object                     # Rational for exp, None for log
    coord: list
    X: object
    Y: object
    steps: list                   # (kind, source XYExpr); step 0 is θ₀
    step_sym: list                # SymPy exp/log nodes; step_sym[0] is None
    src_f: tuple
    stored: list = field(default_factory=list)       # (kind, SymPy in t and th_j)
    stored_f: object = None
    gens: list = field(default_factory=list)

    @property
    def m(self):
        return len(self.steps)

    def theta0(self, xv):
        """θ₀'s principal value at a point (the step-0 evaluation rule)."""
        if self.kind == "exp":
            return mpmath.exp(mpmath.mpf(int(self.q.p)) / int(self.q.q) * xv)
        return mpmath.log(xv)

    def lean_kind(self) -> str:
        if self.kind == "log":
            return ".log"
        qs = f"{self.q.p}/{self.q.q}" if self.q.q != 1 else f"{self.q.p}"
        return f"(.exp ({qs} : ℚ))"

    def lean_tower(self, stored=None) -> str:
        T = "Tower.base"
        for j, (k, arg) in enumerate(stored or self.stored):
            a = G.lean_lvl(arg, j, self.gens)
            T = f"({T}.snoc (.log ({a}) (by decide +kernel)))" if k == "log" else \
                f"({T}.snoc (.exp ({a})))"
        return T

    def lean_input(self, name: str) -> str:
        steps = ", ".join(f"⟨.{k}, {G.xy_lean(a)}⟩" for k, a in self.steps)
        coord = ", ".join(G.lean_lvl(cancel(sp.sympify(c).subs(x, t)), 0, []) for c in self.coord)
        return (f"def {name} : SubInput :=\n"
                f"  {{ n := {self.n}, a := {G.lean_lvl(cancel(self.a.subs(x, t)), 0, [])},\n"
                f"    coord := [{coord}], kind := {self.lean_kind()},\n"
                f"    src := ⟨[{steps}], {G.xy_lean(self.src_f)}⟩,\n"
                f"    m := {self.m}, T := {self.lean_tower()},\n"
                f"    f := {G.lean_lvl(self.stored_f, self.m, self.gens)} }}\n")

    def lean_cert(self) -> str:
        return f"⟨{G.lean_lvl(self.X, 0, [])}, {G.lean_lvl(self.Y, 0, [])}⟩"


def store_sub(P: SubProblem):
    """The stored problem: step 0 is x's step inverted (`log X(t)` or `exp X(t)`); each later
    step and the integrand are the source written in t (x ↦ z/q or z, θ₀ ↦ X(t), y ↦ Y(t))."""
    P.gens = [Symbol(f"th{j}") for j in range(P.m)]
    z = P.gens[0]
    xs = z / P.q if P.kind == "exp" else z
    gens_t = [P.X] + P.gens[1:]
    P.stored = [("log" if P.kind == "exp" else "exp", P.X)]
    for i, (k, arg) in enumerate(P.steps[1:], start=1):
        v = G.xy_sym(arg, xs, P.Y, gens_t[:i])
        if v is None:
            raise Refuse(f"step {i}: an inverse of zero, or a later generator")
        P.stored.append((k, v))
    v = G.xy_sym(P.src_f, xs, P.Y, gens_t)
    if v is None:
        raise Refuse("integrand: an inverse of zero")
    P.stored_f = v


def crosscheck_sub(P: SubProblem, pts=None):
    """Rule 3 as signed off (ADR 0009), extended with θ₀ (ADR 0010, Decision 4)."""
    G.crosscheck(P, pts=pts, theta0=P.theta0)


def translate_sub(f, *, check=True, q=None) -> SubProblem:
    """The user's integrand (a string, parsed unevaluated, or an already built SymPy tree) ->
    SubProblem; raises Refuse. `check=False` skips the cross-check; `q` overrides θ₀'s choice in
    the exp case (tests only)."""
    if isinstance(f, str):
        f = G.parse(f)
    a_tree, n = find_radical_sub(f)
    kind, q0 = choose_theta0(f, a_tree)
    if kind == "exp" and q is not None:
        q0 = Rational(q)
    a_u = radicand_in_theta(a_tree, kind, q0)
    a = a_u.subs(u, x)
    coord, X, Y = G.parametrize(n, a)
    if not G.check_param(n, a, coord, X, Y):
        raise Refuse("internal: the parametrization fails checkParam")
    tr = SubTranslator(a_tree, n, kind, q0)
    src_f = tr.go(f)
    if kind == "log" or q0 == 1:
        arg0 = ("x",)
    else:
        arg0 = ("mul", ("rat", Fraction(int(q0.p), int(q0.q))), ("x",))
    tr.steps[0] = (kind, arg0)
    P = SubProblem(f, n, a, kind, q0, coord, X, Y, tr.steps, tr.step_sym, src_f)
    store_sub(P)
    if check:
        crosscheck_sub(P)
    return P


LEAN_HEADER = """import Risch

open Risch Risch.Run Risch.G0 Risch.G0.Sub

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- The generator `θ_j` at level `k` (0 if `j ≥ k`; never used so). -/
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)

def tag : {i : SubInput} → SubResult i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"
"""
