"""ADR 0014, R3: the producers for the routed run (untrusted).

Each producer reads `toXY`'s problem, as printed by `.lake/build/bin/expcorpus xy` (route, `n`,
the radicand `a` as a rational function, the source steps and integrand as XYExpr JSON trees),
and returns the stored part and the certificate as Lean text, or raises Refuse. The source is
**not** re-derived from SymPy: it is `toXY`'s, computed from `e` by trusted code (ADR 0014,
decision 1). What the producers add (the coordinate, the stored tower and integrand, the
parametrization, Hyp's certificate) is checked by the signed-off checks in the routed run
(`checkParam`, `checkSrc`, `checkParamS`, `checkSrcS`, `checkCurve`, `checkSrcH`, ...).

The producers reuse the front ends' code: ADR 0009's parametrization and storage
(scripts/g0q_frontend.py), ADR 0010's inverted step 0 (scripts/g0q_sub_frontend.py) and ADR
0011's certificate (scripts/hyp_frontend.py). Self-test: scripts/run_route_corpus.py --selftest.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0q_frontend as G  # noqa: E402
import g0q_sub_frontend as GS  # noqa: E402
import hyp_frontend as H  # noqa: E402

x, t = G.x, G.t


class Refuse(Exception):
    """The producer has nothing to offer: the routed run gives ADR 0008's report back."""


def parse_xy(j):
    """An XYExpr JSON tree (expcorpus xy) as the front ends' tuple."""
    tag = j[0]
    if tag in ("x", "y"):
        return (tag,)
    if tag == "gen":
        return ("gen", int(j[1]))
    if tag == "rat":
        return ("rat", Fraction(j[1]))
    if tag in ("add", "mul"):
        return (tag, parse_xy(j[1]), parse_xy(j[2]))
    if tag in ("neg", "inv"):
        return (tag, parse_xy(j[1]))
    if tag == "pow":
        return ("pow", parse_xy(j[1]), int(j[2]))
    raise ValueError(j)


def problem(xy):
    """(route, n, a, steps, f) from expcorpus xy's `xy` object; `a` in SymPy's `x` (read as `x`
    on route g0, as `θ₀` on route sub)."""
    kind = xy["kind"]
    a = sp.sympify(xy["a"], locals={"x": x})
    steps = [(k, parse_xy(arg)) for k, arg in xy["steps"]]
    return kind, int(xy["n"]), sp.cancel(a), steps, parse_xy(xy["f"])


def parametrize(n, a):
    """ADR 0009's parametrization; for `n = 1` (the `expPair` route, `y = a`) the trivial one,
    `t = y`, `X = t`, `Y = t` when `a = x` (ADR 0014's path test for R-exp-1183), else `t = x`,
    `X = t`, `Y = a(t)`."""
    if n == 1:
        if sp.cancel(a - x) == 0:
            return [sp.Integer(0), sp.Integer(1)], t, t
        return [x], t, sp.cancel(a.subs(x, t))
    return G.parametrize(n, a)


def g0_stored(P) -> str:
    tower = "Tower.base"
    for i, ((k, _), u) in enumerate(zip(P.steps, P.stored_args)):
        lu = G.lean_lvl(u, i, P.gens)
        tower = f"({tower}.snoc (.exp ({lu})))" if k == "exp" else \
            f"({tower}.snoc (.log ({lu}) (by decide +kernel)))"
    coord = ", ".join(G.lean_lvl(sp.cancel(sp.sympify(c).subs(x, t)), 0, []) for c in P.coord)
    return f"⟨[{coord}], {P.m}, {tower}, {G.lean_lvl(P.stored_f, P.m, P.gens)}⟩"


def produce_g0(xy):
    """Route g0: ADR 0009's parametrization and storage on toXY's source."""
    kind, n, a, steps, f = problem(xy)
    assert kind == ["g0"]
    try:
        coord, X, Y = parametrize(n, a)
    except G.Refuse as ex:
        raise Refuse(f"g0: {ex}")
    if not G.check_param(n, a, coord, X, Y):
        raise Refuse("g0: the parametrization fails checkParam")
    P = G.Problem(None, n, a, coord, X, Y, steps, [None] * len(steps), f)
    try:
        G.store(P)
    except G.Refuse as ex:
        raise Refuse(f"g0: {ex}")
    return g0_stored(P), P.lean_cert()


def produce_sub(xy):
    """Route sub: ADR 0010's inverted step 0 and storage on toXY's source."""
    kind, n, a, steps, f = problem(xy)
    if kind[0] == "sub-exp":
        sk, q = "exp", sp.Rational(kind[1])
    else:
        sk, q = "log", None
    try:
        coord, X, Y = parametrize(n, a)
    except G.Refuse as ex:
        raise Refuse(f"sub: {ex}")
    if not G.check_param(n, a, coord, X, Y):
        raise Refuse("sub: the parametrization fails checkParam")
    P = GS.SubProblem(None, n, a, sk, q, coord, X, Y, steps, [None] * len(steps), f)
    try:
        GS.store_sub(P)
    except G.Refuse as ex:
        raise Refuse(f"sub: {ex}")
    coordL = ", ".join(G.lean_lvl(sp.cancel(sp.sympify(c).subs(x, t)), 0, []) for c in P.coord)
    stored = f"⟨[{coordL}], {P.m}, {P.lean_tower()}, {G.lean_lvl(P.stored_f, P.m, P.gens)}⟩"
    return stored, P.lean_cert()


def produce_hyp(xy):
    """Route g0 with n = 2, when G0 has no certificate: ADR 0011's certificate, `P = a`,
    `A + B·y` = toXY's integrand reduced (`toH`)."""
    kind, n, a, steps, f = problem(xy)
    if n != 2:
        raise Refuse("hyp: n ≠ 2")
    num, den = sp.fraction(a)
    if den != 1 or sp.degree(num, x) < 3:
        raise Refuse("hyp: the radicand is not a polynomial of degree ≥ 3")
    try:
        pr = H.Problem(None, None, sp.Integer(1), sp.expand(a), f)
        cert, _ = H.produce(pr)
    except (H.Refuse, G.Refuse) as ex:
        raise Refuse(f"hyp: {ex}")
    return f"⟨{H.lean_lvl(pr.A)}, {H.lean_lvl(pr.B)}⟩", H.lean_cert(cert)


def produce_hypB(xy, secs=240):
    """ADR 0017 T1, route g0 with n = 2: ADR 0013's log certificate (scripts/hyp_log_producer.py)
    on toXY's problem, `P = a`, `A + B·y` = toXY's integrand reduced (`toH`). Returns the stored
    part, stage 2a's certificate for the remainder (a `notElementaryLog` answer) or None, and the
    log certificate, all as Lean text."""
    import signal
    import hyp_log_producer as HL
    kind, n, a, steps, f = problem(xy)
    if n != 2:
        raise Refuse("hypB: n ≠ 2")
    num, den = sp.fraction(a)
    if den != 1 or sp.degree(num, x) < 3:
        raise Refuse("hypB: the radicand is not a polynomial of degree ≥ 3")
    try:
        pr = H.Problem(None, None, sp.Integer(1), sp.expand(a), f)
    except (H.Refuse, G.Refuse) as ex:
        raise Refuse(f"hypB: {ex}")

    def alarm(*_):
        raise TimeoutError
    old = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(secs)
    try:
        k, cert, why = HL.certify(pr.P, pr.B)
    except TimeoutError:
        raise Refuse(f"hypB: log producer timeout {secs} s")
    except H.Refuse as ex:
        raise Refuse(f"hypB: {ex}")
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    if k is None:
        raise Refuse(f"hypB: log producer: {why}")
    cA = HL.lean_remcert(pr.P, cert) if k != "integral" else None
    return f"⟨{H.lean_lvl(pr.A)}, {H.lean_lvl(pr.B)}⟩", cA, HL.lean_logcert(pr.P, cert)


def xy_sym(t, yv):
    """An XYExpr tuple as a SymPy expression in `x`, with `y` read as `yv` (no generators)."""
    tag = t[0]
    if tag == "x":
        return x
    if tag == "y":
        return yv
    if tag == "gen":
        raise Refuse("a generator in the source")
    if tag == "rat":
        return sp.Rational(t[1].numerator, t[1].denominator)
    if tag == "add":
        return xy_sym(t[1], yv) + xy_sym(t[2], yv)
    if tag == "mul":
        return xy_sym(t[1], yv) * xy_sym(t[2], yv)
    if tag == "neg":
        return -xy_sym(t[1], yv)
    if tag == "inv":
        return 1 / xy_sym(t[1], yv)
    if tag == "pow":
        return xy_sym(t[1], yv) ** t[2]
    raise ValueError(t)


def produce_g0k(xy):
    """ADR 0017 T2, route g0: ADR 0012's front end from the radicand on (scripts/g0k_frontend.py:
    the candidate fields, the parametrization over `ℚ(√d)`, the integral there) on toXY's problem.
    Returns (d, Lean text of the stored part, Lean text of the witness)."""
    import g0k_frontend as GK
    kind, n, a, steps, f = problem(xy)
    if kind != ["g0"] or n != 2:
        raise Refuse("g0k: not route g0 with n = 2")
    fs = xy_sym(f, sp.Integer(1))
    try:
        G.parametrize(2, a)
    except G.Refuse as ex:
        if "no rational point" not in str(ex):
            raise Refuse(f"g0k: {ex}")
    else:
        raise Refuse("g0k: the conic has a rational point (G0's case)")
    try:
        s, q, r = GK.split_radicand(a)
        if sp.Poly(r, x).degree() != 2:
            raise Refuse("g0k: not a conic")
        den = sp.fraction(sp.together(sp.cancel(fs)))[1]
        poles = [sp.Rational(p) for p in sp.roots(sp.Poly(den, x), filter="Q").keys()] \
            if den.has(x) else []
        for kd, d, x0 in GK.candidates(r, poles):
            K = GK.field_of(d)
            coord, X, Y = GK.param_over(K, d, r, s, q, kd, x0)
            if not GK.check_param_k(K, a, coord, X, Y):
                raise Refuse(f"g0k: the parametrization over Q(sqrt({d})) fails checkParamK")
            fK = GK.xy_rf(f, K, X, Y)
            g = fK * X.deriv()
            C = GK.integrate_over(g)
            if C is None:
                continue
            if not GK.check_cert(g, C):
                raise Refuse(f"g0k: the certificate over Q(sqrt({d})) fails the self-check")
            coordL = ", ".join(GK.lean_coordK(K, d, c) for c in coord)
            logs = ", ".join(f"({GK.lean_K(K, d, c)}, {GK.lean_cpolyK(K, d, p)})" for c, p in C.logs)
            stored = f"⟨[{coordL}], {GK.lean_rfK(fK, d)}⟩"
            wit = (f"⟨{GK.lean_rfK(X, d)}, {GK.lean_rfK(Y, d)}, some {{ v := (show Frac (QF ({d})) "
                   f"from {GK.lean_rfK(C.v, d)}).1, logs := [{logs}] }}⟩")
            return d, stored, wit
    except GK.Refuse as ex:
        raise Refuse(f"g0k: {ex}")
    raise Refuse("g0k: no candidate field: residues outside every Q(sqrt(d)) tried")


# The fields HypK's producer tries on routed problems: ADR 0015's corpus fields plus d = -2 (ADR
# 0024, review L-3). The routed runners write a kernel-checked `Fact (¬ IsSquare d)` instance for
# each `d` used (`run_route_corpus.py`), so any non-square `d` is accepted by the Lean side.
ROUTE_D_VALUES = (-1, 2, 3, 5, -2)


def produce_hypK(xy, secs=300):
    """ADR 0017 T3′, route g0 with n = 2: ADR 0015's producer over `ℚ(√d)`
    (scripts/hyp_k_producer.py) on toXY's problem, for the fields ADR 0015's corpus uses
    (`D_VALUES`). Returns (Lean text of the stored part, d, Lean text of the certificate).
    Main thread only (its time limit is a SIGALRM)."""
    import signal
    import hyp_k_producer as HK
    kind, n, a, steps, f = problem(xy)
    if n != 2:
        raise Refuse("hypK: n ≠ 2")
    num, den = sp.fraction(a)
    if den != 1 or sp.degree(num, x) < 3:
        raise Refuse("hypK: the radicand is not a polynomial of degree ≥ 3")
    try:
        pr = H.Problem(None, None, sp.Integer(1), sp.expand(a), f)
    except (H.Refuse, G.Refuse) as ex:
        raise Refuse(f"hypK: {ex}")

    def alarm(*_):
        raise TimeoutError
    old = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(secs)
    try:
        cls, d = HK.classify(pr.P, pr.B)
        if cls != "quadratic":
            raise Refuse(f"hypK: residue field {cls}")
        if d not in ROUTE_D_VALUES:
            raise Refuse(f"hypK: d = {d} is outside the routed fields {ROUTE_D_VALUES}")
        k, cert = HK.certify_K(pr.P, pr.B, d)
    except TimeoutError:
        raise Refuse(f"hypK: producer timeout {secs} s")
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    if k != "integral":
        raise Refuse(f"hypK: producer: {k if cert is None else 'no integralLogK certificate'}")
    return f"⟨{H.lean_lvl(pr.A)}, {H.lean_lvl(pr.B)}⟩", d, HK.lean_certK(pr.P, d, cert)


def xyk_sym(j, Ysyms):
    """`toXYk`'s source (expcorpus xy's `xyk.src` JSON) as SymPy in `x` and the `Ysyms`."""
    tag = j[0]
    if tag == "x":
        return x
    if tag == "y":
        return Ysyms[int(j[1])]
    if tag == "rat":
        return sp.Rational(Fraction(j[1]).numerator, Fraction(j[1]).denominator)
    if tag == "add":
        return xyk_sym(j[1], Ysyms) + xyk_sym(j[2], Ysyms)
    if tag == "mul":
        return xyk_sym(j[1], Ysyms) * xyk_sym(j[2], Ysyms)
    if tag == "neg":
        return -xyk_sym(j[1], Ysyms)
    if tag == "inv":
        return 1 / xyk_sym(j[1], Ysyms)
    if tag == "pow":
        return xyk_sym(j[1], Ysyms) ** int(j[2])
    raise ValueError(j)


def produce_sq(xyk, secs=240):
    """ADR 0017 T3: ADR 0016's split and component certificates (scripts/sq_frontend.py) on
    `toXYk`'s problem: its radicands as computed (order of first occurrence) and its source.
    Returns (Lean text of the `SqInput` the certificates name, of the stored part, of the
    certificate). Main thread only (its time limit is a SIGALRM)."""
    import signal
    import sq_frontend as SQ
    Qs = [sp.cancel(sp.sympify(a, locals={"x": x})) for a in xyk["P"]]
    Ysyms = [sp.Symbol(f"Y{i}") for i in range(len(Qs))]
    src = xyk_sym(xyk["src"], Ysyms)

    def alarm(*_):
        raise TimeoutError
    old = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(secs)
    try:
        for Q in Qs:
            if sp.fraction(Q)[1].has(x):
                raise Refuse("sq: a radicand with a denominator (checkIndep needs polynomials)")
        Qs = [sp.expand(Q) for Q in Qs]
        SQ.check_independent(Qs)
        mq = SQ.to_mq(src, Qs, Ysyms)
        comps = [sp.cancel(mq.t.get(n, sp.Integer(0))) for n in range(2 ** len(Qs))]
        P = SQ.SqProblem(None, Qs, Ysyms, src, comps)
        kind, data = SQ.sq_cert(P, "sqIn")
    except TimeoutError:
        raise Refuse(f"sq: producer timeout {secs} s")
    except SQ.Refuse as ex:
        raise Refuse(f"sq: {ex}")
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    inp = SQ.lean_input(P)
    stored = "⟨[" + ", ".join(H.lean_lvl(c) for c in comps) + "]⟩"
    ind = SQ.lean_indep(P)
    if kind == "integral":
        cert = f"⟨{ind}, [{', '.join(data)}], none⟩"
    else:
        n, c = data
        cert = f"⟨{ind}, [], some ({n}, {c})⟩"
    return inp, stored, cert
