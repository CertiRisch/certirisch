"""ADR 0016 (signed off 2026-11-10), stage S2: the several-square-roots front end and producer
(untrusted).

From a SymPy integrand f(x) whose fractional powers are all square roots of polynomials in x over
Q, produce an `SqInput` (radicands P_i, the source `XYkExpr`, the stored components c_S) and an
`SqCert` (Bezout pairs, one certificate per component), as Lean text. Nothing here is trusted:
Lean's `checkIndep`, `checkSrcQ` and `checkComp` check everything.

Front-end rules (ADR 0016, "Front-end rules"):
  1. Products of roots stay products: each written sqrt(B) is one root; y_S is formed by the run.
  2. ADR 0009's rule 1 on each radicand: sqrt(c * s^2 * Q) = s*sqrt(Q') only for a positive rational
     square factor; a denominator or a non-constant square factor is refused (branch-sensitive).
  3. Pairwise coprime, squarefree, non-constant radicands (D4); a shared factor is refused
     (D4 needs pairwise coprime radicands, review M-1); a constant radicand is refused.
  4. The stored components are the exact split in Q(x)[y_1..y_k]/(y_i^2 - Q_i); a numerical
     cross-check at 12 points (principal square roots) guards the translation.
  5. Component certificates: S = {} by v1 (computed in Lean by `risch`); deg R_S <= 2 by ADR 0009's
     parametrization (`g0q_frontend.parametrize`) and v1 in t (computed in Lean); deg R_S >= 3 as
     `.log w logs`: stage 2a's (h + b) with no logs (review N-1), else ADR 0013's log producer.

Usage as a module: `translate(f) -> SqProblem` (raises Refuse); `selftest()` with negative controls.
"""
from __future__ import annotations

import random
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import sympy as sp
from sympy import Rational, cancel

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0q_frontend as G  # noqa: E402
import hyp_frontend as H  # noqa: E402
import hyp_log_producer as HL  # noqa: E402

x = sp.Symbol("x")


class Refuse(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# radicands (rules 2-3)
# ---------------------------------------------------------------------------------------------

def normalize_radicand(B):
    """sqrt(B) = m * sqrt(Q): (m positive rational, Q squarefree polynomial with squarefree integer
    content); Refuse on a denominator, a non-constant square factor, or a constant radicand."""
    num, den = sp.fraction(cancel(B))
    if sp.Poly(den, x).degree() > 0:
        raise Refuse("rule 2: radicand with a denominator")
    P = sp.Poly(sp.expand(num / den), x)
    c, facs = P.factor_list()
    c = Rational(c)
    Q = sp.Integer(1)
    for f, e in facs:
        if e % 2 == 0 or e > 1:
            raise Refuse("rule 2: non-constant square factor")
        Q *= f.as_expr()
    if Q == 1:
        raise Refuse("rule 3: constant radicand")
    sign = 1 if c > 0 else -1
    k, N0 = G._sq_int(abs(int(c.p)) * int(c.q))          # |c| = (k/q)^2 * N0 / ... with N0 squarefree
    m = Rational(k, int(c.q))
    Qn = sp.expand(sign * N0 * Q)
    return m, Qn


def check_independent(Qs):
    """D4: squarefree, non-constant, pairwise coprime; Refuse otherwise."""
    for Q in Qs:
        if sp.Poly(Q, x).degree() < 1:
            raise Refuse("rule 3: constant radicand")
        if sp.degree(sp.gcd(Q, sp.diff(Q, x)), x) > 0:
            raise Refuse("rule 3: radicand not squarefree")
    for a, b in combinations(Qs, 2):
        if sp.degree(sp.gcd(a, b), x) > 0:
            raise Refuse("rule 3: radicands share a factor (D4: pairwise coprime)")


def bezout(a, b):
    s, t, g = sp.gcdex(sp.Poly(a, x), sp.Poly(b, x))
    g = g.as_expr()
    if sp.Poly(g, x).degree() != 0:
        raise Refuse("no Bezout pair")
    return cancel(s.as_expr() / g), cancel(t.as_expr() / g)


# ---------------------------------------------------------------------------------------------
# the multiquadratic algebra (bitmask indices), exact
# ---------------------------------------------------------------------------------------------

class MQ:
    def __init__(self, Qs, t):
        self.Qs, self.t = Qs, {k: v for k, v in t.items() if v != 0}

    @staticmethod
    def const(Qs, c):
        return MQ(Qs, {0: c})

    def __add__(self, o):
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = cancel(t.get(k, 0) + v)
        return MQ(self.Qs, t)

    def __neg__(self):
        return MQ(self.Qs, {k: -v for k, v in self.t.items()})

    def __mul__(self, o):
        t = {}
        for a, u in self.t.items():
            for b, v in o.t.items():
                f = u * v
                for i in range(len(self.Qs)):
                    if (a & b) >> i & 1:
                        f *= self.Qs[i]
                t[a ^ b] = t.get(a ^ b, 0) + f
        return MQ(self.Qs, {k: cancel(v) for k, v in t.items()})

    def conj(self, J):
        return MQ(self.Qs, {a: (-v if bin(a & J).count("1") % 2 else v) for a, v in self.t.items()})

    def inv(self):
        k = len(self.Qs)
        prod = MQ.const(self.Qs, sp.Integer(1))
        for J in range(1, 2 ** k):
            prod = prod * self.conj(J)
        N = self * prod
        if set(N.t) - {0} or 0 not in N.t:
            raise Refuse("norm not rational (a bug) or zero")
        return MQ(self.Qs, {a: cancel(v / N.t[0]) for a, v in prod.t.items()})

    def __pow__(self, e):
        if e < 0:
            return self.inv() ** (-e)
        r = MQ.const(self.Qs, sp.Integer(1))
        for _ in range(e):
            r = r * self
        return r


def to_mq(e, Qs, Ysyms):
    if e == x or e.is_Number:
        return MQ.const(Qs, e)
    if e in Ysyms:
        return MQ(Qs, {2 ** Ysyms.index(e): sp.Integer(1)})
    if e.is_Add:
        r = MQ.const(Qs, sp.Integer(0))
        for a in e.args:
            r = r + to_mq(a, Qs, Ysyms)
        return r
    if e.is_Mul:
        r = MQ.const(Qs, sp.Integer(1))
        for a in e.args:
            r = r * to_mq(a, Qs, Ysyms)
        return r
    if e.is_Pow and e.exp.is_Integer:
        return to_mq(e.base, Qs, Ysyms) ** int(e.exp)
    raise Refuse("not a square-root expression")


# ---------------------------------------------------------------------------------------------
# the source XYkExpr (Lean text) from an expression in x and Y_i
# ---------------------------------------------------------------------------------------------

def xyk_lean(e, Ysyms) -> str:
    if e == x:
        return ".x"
    if e in Ysyms:
        return f"(.y {Ysyms.index(e)})"
    if e.is_Rational:
        q = Rational(e)
        return f"(.rat ({q.p}/{q.q} : ℚ))" if q.q != 1 else f"(.rat ({q.p} : ℚ))"
    if e.is_Add:
        args = list(e.args)
        out = xyk_lean(args[0], Ysyms)
        for a in args[1:]:
            out = f"(.add {out} {xyk_lean(a, Ysyms)})"
        return out
    if e.is_Mul:
        args = list(e.args)
        out = xyk_lean(args[0], Ysyms)
        for a in args[1:]:
            out = f"(.mul {out} {xyk_lean(a, Ysyms)})"
        return out
    if e.is_Pow and e.exp.is_Integer:
        k = int(e.exp)
        b = xyk_lean(e.base, Ysyms)
        if k == -1:
            return f"(.inv {b})"
        if k < 0:
            return f"(.inv (.pow {b} {-k}))"
        return f"(.pow {b} {k})"
    raise Refuse("cannot write the source")


# ---------------------------------------------------------------------------------------------
# translation
# ---------------------------------------------------------------------------------------------

class SqProblem:
    def __init__(self, f, Qs, Ysyms, src, comps):
        self.f, self.Qs, self.Ysyms, self.src, self.comps = f, Qs, Ysyms, src, comps


def translate(f, *, check=True) -> SqProblem:
    f = sp.sympify(f)
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        raise Refuse("not algebraic")
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows:
        raise Refuse("no radical")
    if any(not (p.exp.is_Rational and p.exp.q == 2) for p in pows):
        raise Refuse("not square roots only")
    if any(any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)) for p in pows):
        raise Refuse("nested radical")
    Qs, Ysyms, sub = [], [], {}
    for B in sorted({p.base for p in pows}, key=str):
        m, Q = normalize_radicand(B)
        if Q in Qs:
            i = Qs.index(Q)
        else:
            Qs.append(Q)
            Ysyms.append(sp.Symbol(f"Y{len(Ysyms)}"))
            i = len(Qs) - 1
        for p in pows:
            if p.base == B:
                a = int(p.exp.p)                         # odd
                sub[p] = B ** ((a - 1) // 2) * (m * Ysyms[i])
    if len(Qs) < 2:
        raise Refuse("one radicand: ADRs 0009-0011")
    check_independent(Qs)
    src = f.xreplace(sub)
    mq = to_mq(src, Qs, Ysyms)
    comps = [mq.t.get(n, sp.Integer(0)) for n in range(2 ** len(Qs))]
    P = SqProblem(f, Qs, Ysyms, src, comps)
    if check:
        crosscheck(P)
    return P


def crosscheck(P: SqProblem, n=12, seed=20261110):
    rng = random.Random(seed)
    fl = sp.lambdify(x, P.f, "mpmath")
    ok = 0
    import mpmath as mp
    for _ in range(n):
        xv = mp.mpc(rng.uniform(-3, 3), rng.uniform(-3, 3))
        try:
            fv = fl(xv)
            ys = [mp.sqrt(complex(sp.lambdify(x, Q, "mpmath")(xv))) for Q in P.Qs]
            tot = 0
            for nn, c in enumerate(P.comps):
                if c == 0:
                    continue
                term = complex(sp.lambdify(x, c, "mpmath")(xv))
                for i in range(len(P.Qs)):
                    if nn >> i & 1:
                        term *= ys[i]
                tot += term
            if abs(tot - fv) <= 1e-9 * max(1, abs(fv)):
                ok += 1
            else:
                raise Refuse("cross-check: the split does not match the integrand")
        except Refuse:
            raise
        except Exception:  # noqa: BLE001
            continue
    if ok < 8:
        raise Refuse("cross-check: too few points evaluated")


# ---------------------------------------------------------------------------------------------
# certificates
# ---------------------------------------------------------------------------------------------

def radprod(P: SqProblem, n):
    R = sp.Integer(1)
    for i, Q in enumerate(P.Qs):
        if n >> i & 1:
            R *= Q
    return sp.expand(R)


def comp_cert(P: SqProblem, n):
    """('zero',) | ('rat',) | ('g0', X, Y, coord) | ('log', w, logs) | ('refute', HypCert); Refuse."""
    c = P.comps[n]
    if c == 0:
        return ("zero",)
    if n == 0:
        return ("rat",)
    R = radprod(P, n)
    d = int(sp.degree(R, x))
    if d <= 2:
        try:
            coord, X, Y = G.parametrize(2, R)
        except G.Refuse as r:
            raise Refuse("genus-0 component: " + str(r))
        return ("g0", X, Y, coord)
    # deg >= 3: stage 2a's (h + b), else the log producer
    try:
        h = H.hermite(cancel(c * R), R)
        if h is not None:
            cr = H.cr_of(c, R, h)
            if not sp.fraction(cr)[1].free_symbols and H.res_inf_q(R, cr) == 0:
                kind, wb = H.lin_witness(R, cr)
                if kind == "sol":
                    return ("log", cancel(h + wb), [])
                # stage 2a refutes the component (ADR 0016 S3): its certificate on `compHyp`
                ss, tt, g = sp.gcdex(sp.Poly(R, x), sp.Poly(sp.diff(R, x), x))
                if g.as_expr() != 1:
                    raise Refuse("component radicand not squarefree")
                return ("refute", H.Cert(ss.as_expr(), tt.as_expr(), h, (kind, wb)))
    except H.Refuse:
        pass
    kind, cert, why = HL.certify(R, c)
    if kind == "integral":
        return ("log", cert[0], cert[1])
    if kind == "notElementary":
        raise Refuse("component not elementary (log part + remainder)")
    raise Refuse("component: " + why)


def lean_comp(P: SqProblem, n, cc, name) -> str:
    if cc[0] == "zero":
        return ".zero"
    if cc[0] == "rat":
        return f"(ratc {name})"
    if cc[0] == "g0":
        _, X, Y, coord = cc
        cl = ", ".join(H.lean_lvl(cancel(ci)) for ci in coord)
        return (f"(g0c {name} {n} {H.lean_lvl(X.subs(G.t, x))} {H.lean_lvl(Y.subs(G.t, x))} "
                f"[{cl}])")
    _, w, logs = cc
    ls = ", ".join(f"⟨{H.lean_q(Fraction(int(sp.Rational(q).p), int(sp.Rational(q).q)))}, "
                   f"{H.lean_lvl(a)}, {H.lean_lvl(b)}⟩" for q, a, b in logs)
    return f"(.log {H.lean_lvl(w)} [{ls}])"


def sq_cert(P: SqProblem, name: str):
    """('integral', [component certificates as Lean]) when every component is certified, or
    ('notElementary', (n, stage-2a certificate as Lean)) when stage 2a refutes component n (ADR 0016
    S3: Q4's `notElementary` case); Refuse otherwise. A refutation wins over another component's
    refusal: it alone decides (Q5, Q6)."""
    certs, why = [], None
    for n in range(2 ** len(P.Qs)):
        try:
            cc = comp_cert(P, n)
        except Refuse as r:
            why = why or r
            continue
        if cc[0] == "refute":
            return "notElementary", (n, H.lean_cert(cc[1]))
        certs.append(lean_comp(P, n, cc, name))
    if why is not None:
        raise why
    return "integral", certs


def lean_guard(name: str, inp: str, ind: str, certs: list, refute=None) -> str:
    """The corpus guard for an entry: every component certified and no refutation (`integral`),
    or no component certificates and a refutation `(n, c₂)` (`notElementary`)."""
    if refute is None:
        return f'#guard runQ {name} ⟨{ind}, [{", ".join(certs)}], none⟩ == "integral"'
    n, c = refute
    return f'#guard runQ {name} ⟨{ind}, [], some ({n}, {c})⟩ == "notElementary"'


def lean_input(P: SqProblem) -> str:
    Ps = ", ".join(H.lean_lvl(Q) for Q in P.Qs)
    cs = ", ".join(H.lean_lvl(c) for c in P.comps)
    return f"⟨[{Ps}], {xyk_lean(P.src, P.Ysyms)}, [{cs}]⟩"


def lean_indep(P: SqProblem) -> str:
    sq = []
    for Q in P.Qs:
        s, t = bezout(Q, sp.diff(Q, x))
        sq.append(f"({H.lean_lvl(s)}, {H.lean_lvl(t)})")
    cop = []
    k = len(P.Qs)
    for i in range(k):
        for j in range(i + 1, k):
            u, v = bezout(P.Qs[i], P.Qs[j])
            cop.append(f"({H.lean_lvl(u)}, {H.lean_lvl(v)})")
    return f"⟨[{', '.join(sq)}], [{', '.join(cop)}]⟩"


LEAN_HEADER = """import Risch

/-! Generated by scripts/run_sqcorpus.py (ADR 0016 S2–S3); do not edit by hand. -/

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Sqrt

local notation "X" => Lvl.x 0

def kindQ {inp : SqInput} : SqResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def runQ (inp : SqInput) (c : SqCert) : String := kindQ (rischSq (fun _ => some c) inp)

/-- v1's own certificate (the run's integrator) for a level-0 integrand. -/
def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def ratc (inp : SqInput) : CompCert := v1c (mqGet inp.comps 0)

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero
"""


def selftest():
    bad = 0
    def check(name, cond):
        nonlocal bad
        print(("ok   " if cond else "FAIL ") + name)
        bad += not cond
    P = translate(sp.sympify("1/(sqrt(1-x)*sqrt(1+x))"))
    check("1/(sqrt(1-x)sqrt(1+x)): one component (index 3)", [i for i, c in enumerate(P.comps) if c != 0] == [3])
    check("  its certificate is g0", comp_cert(P, 3)[0] == "g0")
    P = translate(sp.sympify("1/(sqrt(x)+sqrt(x+1))"))
    check("1/(sqrt x + sqrt(x+1)): components 1 and 2", [i for i, c in enumerate(P.comps) if c != 0] == [1, 2])
    P = translate(sp.sympify("(3*x**2+1)/(2*(x**3+x))*sqrt(x)*sqrt(x**2+1)"))
    check("(sqrt(x^3+x))': log certificate with w = 1", comp_cert(P, 3) == ("log", 1, []))
    # negative controls
    for t, why in [("sqrt(x)*sqrt(x**2+x)", "share a factor"), ("sqrt((x+1)**2*x)*sqrt(x+2)", "square factor"),
                   ("sqrt(1/x)*sqrt(x+1)", "denominator"), ("sqrt(2)*sqrt(x)", "constant radicand"),
                   ("sqrt(x)", "one radicand")]:
        try:
            translate(sp.sympify(t)); check(f"negative {t}: refused", False)
        except Refuse as r:
            check(f"negative {t}: refused ({r})", why in str(r))
    P = translate(sp.sympify("1/(sqrt(x)*sqrt(x**2+1))"))
    cc = comp_cert(P, 3)
    check("dx/sqrt(x^3+x): stage 2a refutes component 3", cc[0] == "refute" and cc[1].lin[0] == "incons")
    kind, data = sq_cert(P, "E")
    check("  the entry's answer is notElementary, refuting component 3", kind == "notElementary" and data[0] == 3)
    g = lean_guard("E", "inp", "ind", [], data)
    check("  its guard has the refutation and expects notElementary",
          g.startswith("#guard runQ E ⟨ind, [], some (3, ") and g.endswith('⟩ == "notElementary"'))
    # honest controls: certified entries carry no refutation
    P = translate(sp.sympify("(3*x**2+1)/(2*(x**3+x))*sqrt(x)*sqrt(x**2+1)"))
    kind, data = sq_cert(P, "E")
    check("(sqrt(x^3+x))': integral, not refuted", kind == "integral")
    g = lean_guard("E", "inp", "ind", data)
    check("  its guard has no refutation (`none`)", g.endswith(', none⟩ == "integral"') and "some" not in g)
    P = translate(sp.sympify("1/(sqrt(1-x)*sqrt(1+x))"))
    check("1/(sqrt(1-x)sqrt(1+x)): integral, not refuted", sq_cert(P, "E")[0] == "integral")
    # the cross-check rejects a wrong split
    P = translate(sp.sympify("1/(sqrt(1-x)*sqrt(1+x))"), check=False)
    P.comps[3] = 2 * P.comps[3]
    try:
        crosscheck(P); check("negative: a doubled component fails the cross-check", False)
    except Refuse:
        check("negative: a doubled component fails the cross-check", True)
    print(f"{bad} failure(s)")
    return bad


if __name__ == "__main__":
    sys.exit(1 if selftest() else 0)
