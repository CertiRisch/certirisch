"""Build the exp/log smoke corpus, corpus/explog.json (Phase 3 exit, item 1).

Usage:
    ~/venvs/risch/bin/python -I scripts/make_expcorpus.py RUBI_DIR
    ~/venvs/risch/bin/python -I scripts/make_expcorpus.py --exprs-only

`--exprs-only` (ADR 0008 S6) adds each entry's source expression, `expr` (a JSON tree with sugar,
read by `lake exe expcorpus expr`), to the committed corpus/explog.json and
corpus/explog_excluded.json without regenerating anything else; an entry whose integrand has a
function without exp/log sugar gets `expr_skip` with the reason instead. A full generation emits
`expr` too.

RUBI_DIR holds two files of Rubi's test suite (MIT licence, copied to
corpus/LICENSE-rubi-testsuite.txt; SymPy's BSD licence is sources/sympy-1.14.0-LICENSE.txt),
downloaded from
https://raw.githubusercontent.com/RuleBasedIntegration/MathematicaSyntaxTestSuite/master/
  "2 Exponentials/2.3 Exponential functions.m"
      sha256 5c9cc0d2b01435384ddb325a81abae1b5114b87d9540a92ab6019e6b13539849
  "3 Logarithms/3.5 Logarithm functions.m"
      sha256 7b93cdd748a4a52e456851dc9a05bf984b84e80182ee99a402042f7b431ae1a3
They are untrusted data: only parsed (sympy.parsing.mathematica), never run.

Sources and their expected answers:
* SymPy 1.14.0, sympy/integrals/tests/test_risch.py: the integrands of
  test_integrate_hyperexponential, test_integrate_primitive, test_risch_integrate,
  test_risch_integrate_float, test_NonElementaryIntegral, test_xtothex and
  test_issue_23948 that lie in our class, with the answer the test asserts
  (a NonElementaryIntegral part, or `b = False`, means notElementary).
* Rubi: every entry of the two files whose integrand has no parameter (only x),
  converts to an exp/log tower over Q(x), and has rational coefficients. Expected
  `integral` when Rubi's antiderivative uses only elementary functions; then the
  antiderivative is checked numerically against the integrand (`verified`).
  Expected `notElementary` only as **presumed** when Rubi's answer uses a special
  function (Ei, erf, erfi, polylog, li, ...): Rubi does not prove non-elementarity.
* Bronstein: Symbolic Integration I (2nd ed.) Examples 5.6.2 (pp.151-152) and 6.1.1
  (p.186), and the 1998 tutorial's Example 11 (the same integrand as 5.6.2, p.25).
* The three Phase 3 exit examples (Gaussian, e^x/x, e^x(1 + x)).
* Hand-written edge cases (PLAN.md §6): zero, a constant, exp(x + log x) on a hand-built tower,
  nested exp and log, repeated poles, li, a log step over an exp step, and one input on which
  `risch` answers `unknown` (Test/UnknownIffExample.lean), so that the log of cited questions
  is exercised; and its variant T4b (ADR 0007), an `unknown` that B1 decides.

Each integrand is converted to a tower by SymPy's DifferentialExtension (its
extensions, in order; SymPy's t_i is our generator t_{i+1}) and the integrand to an
element of the top level (DE.fa / DE.fd). Entries are rejected (and listed in
corpus/explog_excluded.json with the reason) when the extension has an algebraic or
tangent step, a non-rational constant, a parameter, or a float that is not a short
decimal. Rewrites made by hand (a float written as a fraction, a constant factor
dropped, log 5 replaced by a rational) are recorded in the entry's `note`.
"""

import json
import multiprocessing as mp
import os
import resource
import sys
from pathlib import Path

from sympy import (E, Add, Float, Integer, Mul, Pow, Rational, Symbol, cancel, coth, cosh, csch,
                   diff, exp, log, nsimplify, sech, sinh, sympify, tanh)
from sympy.integrals.risch import DifferentialExtension
from sympy.parsing.mathematica import parse_mathematica

ROOT = Path(__file__).resolve().parent.parent
x = Symbol("x")
CHILD_SECS = 30
CHILD_MEM = 3 * 1024**3


class Reject(Exception):
    pass


# ---------------------------------------------------------------------------
# Expression trees (the runner's JSON format, Scripts/ExpCorpus.lean)

def tree(e, names):
    """SymPy expression in x and the tower symbols -> JSON tree."""
    if e in names:
        return names[e]
    if e.is_Rational:
        return str(Rational(e))
    if isinstance(e, Add):
        return ["+"] + [tree(a, names) for a in e.args]
    if isinstance(e, Mul):
        return ["*"] + [tree(a, names) for a in e.args]
    if isinstance(e, Pow) and e.exp.is_Integer:
        return ["^", tree(e.base, names), str(int(e.exp))]
    raise Reject(f"not a rational expression in the tower: {e}")


def convert(f):
    """Integrand f (SymPy, in x) -> (tower, top-level element, description)."""
    try:
        DE = DifferentialExtension(f, x)
    except NotImplementedError as err:
        raise Reject(f"DifferentialExtension: {err}")
    names = {x: "x"}
    for k, s in enumerate(DE.T[1:]):
        names[s] = f"t{k + 1}"
    tower, desc = [], []
    for k in range(1, len(DE.T)):
        case, ext, arg = DE.cases[k], DE.exts[k], DE.extargs[k]
        if case == "exp" and ext == "exp":
            tower.append(["exp", tree(cancel(arg), names)])
            desc.append(f"t{k} = exp({arg})")
        elif case == "primitive" and ext == "log":
            tower.append(["log", tree(cancel(arg), names)])
            desc.append(f"t{k} = log({arg})")
        else:
            raise Reject(f"extension {case}/{ext} not in our class")
    g = cancel(DE.fa.as_expr() / DE.fd.as_expr())
    free = g.free_symbols - set(names)
    if free:
        raise Reject(f"parameters {free}")
    return tower, tree(g, names), "; ".join(desc), DE


# ---------------------------------------------------------------------------
# Numeric checks (an antiderivative F of f: F' = f at random points)

def tree_expr(j, gens):
    """JSON tree -> SymPy expression (the generators t_k are `gens[k-1]`)."""
    if isinstance(j, str):
        if j == "x":
            return x
        if j.startswith("t"):
            return gens[int(j[1:]) - 1]
        return Rational(j)
    op, args = j[0], j[1:]
    if op == "+":
        return Add(*[tree_expr(a, gens) for a in args])
    if op == "*":
        return Mul(*[tree_expr(a, gens) for a in args])
    if op == "-":
        return tree_expr(args[0], gens) - tree_expr(args[1], gens)
    if op == "neg":
        return -tree_expr(args[0], gens)
    if op == "/":
        return tree_expr(args[0], gens) / tree_expr(args[1], gens)
    if op == "^":
        return tree_expr(args[0], gens) ** int(args[1])
    raise Reject(f"bad tree {j}")


def tower_desc(tower):
    """`t1 = exp(x); t2 = log(...)`, in our names (t_k is the generator of level k)."""
    gens = [Symbol(f"t{k + 1}") for k in range(len(tower))]
    return "; ".join(f"t{k + 1} = {kind}({tree_expr(e, gens)})"
                     for k, (kind, e) in enumerate(tower))


HYPERBOLIC = (sinh, cosh, tanh, coth, sech, csch)


def close(a, b, pts=(Rational(37, 100), Rational(13, 10), Rational(271, 100))):
    """a = b numerically at each point, with a relative tolerance (towers such as
    e^{e^{e^x}} reach about 10^(10^6) at x = 2.71)."""
    for p in pts:
        va, vb = a.subs(x, p).evalf(60), b.subs(x, p).evalf(60)
        d = abs(va - vb)
        if not (d.is_finite and vb.is_finite) or d > Rational(1, 10**20) * (1 + abs(vb)):
            return False  # NaN or infinity fails (the first run accepted a 0/0: R-log-299)
    return True


def check_antiderivative(F, f):
    return close(diff(F, x), f)


def _child(fn, args, q):
    resource.setrlimit(resource.RLIMIT_AS, (CHILD_MEM, CHILD_MEM))
    try:
        q.put(("ok", fn(*args)))
    except Exception as err:  # noqa: BLE001
        q.put(("error", f"{type(err).__name__}: {err}"))


def limited(fn, *args, secs=CHILD_SECS):
    """Run fn(*args) in a child process with a time and memory limit."""
    q = mp.Queue()
    p = mp.Process(target=_child, args=(fn, args, q))
    p.start()
    p.join(secs)
    if p.is_alive():
        p.kill()
        p.join()
        return ("timeout", None)
    return q.get() if not q.empty() else ("error", "child died")


# ---------------------------------------------------------------------------
# Sources

SYMPY = "SymPy 1.14.0 sympy/integrals/tests/test_risch.py"


def sympy_entries():
    t0e = exp(x)
    L = []

    def add(i, line, f, expected, note=""):
        L.append(dict(id=f"S-{i}", source=f"{SYMPY}, line {line}", f_sympy=str(f),
                      expected=expected, strength="source", note=note))

    # test_integrate_hyperexponential
    add("hexp-x2", 266, exp(x**2), "notElementary")
    add("hexp-x", 270, exp(x), "integral")
    add("hexp-ratexp", 274,
        (25*t0e**6 - 10*t0e**5 + 7*t0e**4 - 8*t0e**3 + 13*t0e**2 + 2*t0e - 1)
        / (25*t0e**6 + 35*t0e**4 + 11*t0e**2 + 1), "integral")
    add("hexp-expexp", 278, 2*exp(x)*exp(2*exp(x)), "integral",
        "integrand 2*t0*t**2 with t = exp(exp(x)), written as 2 e^x e^{2e^x}")
    add("hexp-e9", 282, 27*(x*exp(x) - 6*exp(x) - 1)*exp(exp(x))/(x - 6)**2, "integral",
        "the test's integrand times the constant e^9 (dropped: not in Q); t = exp(-exp(x))")
    add("hexp-x2ex", 285, x**2/2*exp(x), "integral")
    add("hexp-1pt", 287, (1 + exp(x))/exp(x), "integral")
    add("hexp-x1pex", 289, x/(1 + exp(x)), "notElementary")
    t0, t1 = log(x), exp(x**2)
    a = ((8*x**7 - 12*x**5 + 6*x**3 - x)*t1**4 +
         (8*t0*x**7 - 8*t0*x**6 - 4*t0*x**5 + 2*t0*x**3 + 2*t0*x**2 - t0*x +
          24*x**8 - 36*x**6 - 4*x**5 + 22*x**4 + 4*x**3 - 7*x**2 - x + 1)*t1**3
         + (8*t0*x**8 - 4*t0*x**6 - 16*t0*x**5 - 2*t0*x**4 + 12*t0*x**3 +
            t0*x**2 - 2*t0*x + 24*x**9 - 36*x**7 - 8*x**6 + 22*x**5 + 12*x**4 -
            7*x**3 - 6*x**2 + x + 1)*t1**2 + (8*t0*x**8 - 8*t0*x**6 - 16*t0*x**5 +
            6*t0*x**4 + 10*t0*x**3 - 2*t0*x**2 - t0*x + 8*x**10 - 12*x**8 - 4*x**7
            + 2*x**6 + 12*x**5 + 3*x**4 - 9*x**3 - x**2 + 2*x)*t1 + 8*t0*x**7 -
         12*t0*x**6 - 4*t0*x**5 + 8*t0*x**4 - t0*x**2 - 4*x**7 + 4*x**6 +
         4*x**5 - 4*x**4 - x**3 + x**2)
    d = ((8*x**7 - 12*x**5 + 6*x**3 - x)*t1**4 + (24*x**8 + 8*x**7 - 36*x**6 - 12*x**5 +
         18*x**4 + 6*x**3 - 3*x**2 - x)*t1**3 + (24*x**9 + 24*x**8 - 36*x**7 - 36*x**6 +
         18*x**5 + 18*x**4 - 3*x**3 - 3*x**2)*t1**2 + (8*x**10 + 24*x**9 - 12*x**8 -
         36*x**7 + 6*x**6 + 18*x**5 - x**4 - 3*x**3)*t1 + 8*x**10 - 12*x**8 +
         6*x**6 - x**4)
    add("hexp-logx2", 297, a/d, "notElementary")
    # test_integrate_primitive
    add("prim-log", 389, log(x), "integral")
    add("prim-xlog", 390, x/log(x), "notElementary")
    add("prim-loglog1", 394, log(x)/log(x + 1), "notElementary")
    add("prim-logloglog", 399, log(log(x))/log(x), "notElementary")
    t = log(x)
    add("prim-rat", 404,
        (x**2*t**3 + (3*x**2 + x)*t**2 + (3*x**2 + 2*x)*t + x**2 + x)
        / (x**2*t**4 + 4*x**2*t**3 + 6*x**2*t**2 + 4*x**2*t + x**2), "notElementary")
    # test_risch_integrate
    add("ri-gsoc", 672, (1 + 2*x**2 + x**4 + 2*x**3*exp(2*x**2))
        / (x**4*exp(x**2) + 2*x**2*exp(x**2) + exp(x**2)), "notElementary")
    add("ri-logxex", 680, log(x/exp(x) + 1), "notElementary")
    add("ri-logxx", 701, x*log(x), "integral", "log(x**x), which SymPy rewrites to x*log(x)")
    add("ri-logsqrt", 704, log(x)/2, "integral", "log(sqrt(x)) = log(x)/2")
    add("ri-float", 708, (-60*exp(x) - Rational(96, 5)*exp(4*x))*exp(4*x), "integral",
        "the float 19.2 written as 96/5")
    # test_NonElementaryIntegral, test_xtothex
    add("ne-xxlog", 713, exp(x*log(x))*log(x), "notElementary", "x**x*log(x), x**x = exp(x*log(x))")
    add("ne-xx", 719, exp(x*log(x)), "notElementary", "x**x = exp(x*log(x))")
    # test_issue_23948 (log(5) replaced by the rational 2: the identity is polynomial in it)
    c = Integer(2)
    u = -log(x)**2 - 2*x*log(x) + exp(x) + c - x**2 - x
    f = (((-2*x**5 + 28*x**4 - 144*x**3 + 324*x**2 - 270*x)*log(x)**2
          + (-4*x**6 + 56*x**5 - 288*x**4 + 648*x**3 - 540*x**2)*log(x)
          + (2*x**5 - 28*x**4 + 144*x**3 - 324*x**2 + 270*x)*exp(x)
          + (2*x**5 - 28*x**4 + 144*x**3 - 324*x**2 + 270*x)*c
          - 2*x**7 + 26*x**6 - 116*x**5 + 180*x**4 + 54*x**3 - 270*x**2)*log(u)**2
         + ((4*x**5 - 44*x**4 + 168*x**3 - 216*x**2 - 108*x + 324)*log(x)
            + (-2*x**5 + 24*x**4 - 108*x**3 + 216*x**2 - 162*x)*exp(x)
            + 4*x**6 - 42*x**5 + 144*x**4 - 108*x**3 - 324*x**2 + 486*x)*log(u)) \
        / (x*exp(x)**2*log(x)**2 + 2*x**2*exp(x)**2*log(x) - x*exp(x)**3
           + (-x*c + x**3 + x**2)*exp(x)**2)
    F = (x**4 - 12*x**3 + 54*x**2 - 108*x + 81)*exp(-2*x)*log(u)**2
    add("issue23948", 763, f, "integral", "log(5) replaced by 2 (the identity is polynomial "
        "in this constant, and is re-checked numerically)")
    L[-1]["antiderivative"] = str(F)
    return L


def bronstein_entries():
    t = log(x)
    f562 = (2*t**2 - t - x**2) / (t**3 - x**2*t)
    return [
        dict(id="B-5.6.2", f_sympy=str(f562), expected="notElementary", strength="source",
             source="Bronstein, Symbolic Integration I, 2nd ed., Example 5.6.2, pp.151-152; "
                    "Bronstein 1998 tutorial, Example 11, pp.24-25", note=""),
        dict(id="B-6.1.1", f_sympy=str(exp(x)/x), expected="notElementary", strength="source",
             source="Bronstein, Symbolic Integration I, 2nd ed., Example 6.1.1, p.186", note=""),
    ]


def exit_entries():
    return [
        dict(id="X-gaussian", f_sympy=str(exp(-x**2)), expected="notElementary",
             strength="source", source="PLAN.md Phase 3 exit example (Test/Kernel/ExitExamples.lean)",
             note=""),
        dict(id="X-expx-x", f_sympy=str(exp(x)/x), expected="notElementary", strength="source",
             source="PLAN.md Phase 3 exit example (Test/Kernel/ExitExamples.lean)", note=""),
        dict(id="X-expx-1x", f_sympy=str(exp(x)*(1 + x)), expected="integral",
             strength="source", source="PLAN.md Phase 3 exit example (Test/Kernel/ExitExamples.lean)",
             note="", antiderivative=str(x*exp(x))),
    ]


def hand_entries():
    """PLAN.md §6 "hand-written edge cases"; a given `tower`/`f` is used as is (no
    DifferentialExtension), so towers SymPy would simplify can be stated."""
    src = "hand-written edge case (PLAN.md §6, Corpus)"
    return [
        dict(id="H-zero", f_sympy="0", expected="integral", strength="verified", source=src,
             note="", antiderivative="0"),
        dict(id="H-const", f_sympy="3", expected="integral", strength="verified", source=src,
             note="", antiderivative="3*x"),
        dict(id="H-exp-x-plus-logx", f_sympy="x*exp(x)", expected="integral", source=src,
             note="tower log x, exp(x + log x) given by hand: t2 = x e^x",
             tower=[["log", "x"], ["exp", ["+", "x", "t1"]]], f="t2",
             antiderivative="(x - 1)*exp(x)"),
        dict(id="H-exp-x-plus-logx-ne", f_sympy="exp(x)/x", expected="notElementary",
             strength="source", source=src + "; e^x/x as in Bronstein Example 6.1.1, p.186",
             note="tower log x, exp(x + log x) given by hand; f = t2/x^2 = e^x/x",
             f=["/", "t2", ["^", "x", "2"]],
             tower=[["log", "x"], ["exp", ["+", "x", "t1"]]]),
        dict(id="H-nested-exp", f_sympy="exp(exp(exp(x)))*exp(exp(x))*exp(x)",
             expected="integral", source=src, note="", antiderivative="exp(exp(exp(x)))"),
        dict(id="H-nested-log", f_sympy="1/(x*log(x)*log(log(x)))", expected="integral",
             source=src, note="", antiderivative="log(log(log(x)))"),
        dict(id="H-repeated-pole", f_sympy="1/(exp(x) + 1)**2", expected="integral", source=src,
             note="", antiderivative="x - log(exp(x) + 1) + 1/(exp(x) + 1)"),
        dict(id="H-repeated-pole-log", f_sympy="1/(x*(log(x) + 1)**3)", expected="integral",
             source=src, note="", antiderivative="-1/(2*(log(x) + 1)**2)"),
        dict(id="H-li", f_sympy="1/log(x)", expected="notElementary", strength="source",
             source="li(x); proved in Lean: Risch.li_not_elementary (Risch/Examples/Li.lean)",
             note=""),
        dict(id="H-unknown-T4", f_sympy="exp(x/2 - exp(x)/((1 - 2*x)*exp(x**2)))",
             expected="notElementary", strength="source",
             source="Test/UnknownIffExample.lean: risch answers unknown citing one question "
                    "(qT4); int_not_elementary proves the integral not elementary",
             note="tower e^x, e^{x^2}, e^{b0} with b0 = x/2 - e^x/((1 - 2x) e^{x^2}) given by "
                  "hand; included so that the corpus has an `unknown` answer to log",
             tower=[["exp", "x"], ["exp", ["^", "x", "2"]],
                    ["exp", ["-", ["/", "x", "2"],
                             ["/", "t1", ["*", ["-", "1", ["*", "2", "x"]], "t2"]]]]],
             f="t3"),
        dict(id="H-unknown-T4b", f_sympy="exp(-x**2/2 - exp(x)/((1 - 2*x)*exp(x**2)))",
             expected="notElementary", strength="presumed",
             source="constructed (ADR 0007, gain example T4b; v1 called it V1): H-unknown-T4's tower with x/2 in b0 "
                    "replaced by -x**2/2",
             note="today's risch answers unknown, citing one question at the degree-bound site; "
                  "B1 (ADR 0007) answers that question no by its m-not-integer exit "
                  "(b1_no_of_m_not_int), so with the local corollary the integral is not "
                  "elementary; presumed: not machine-checked end to end. The switch to B1 flips "
                  "this entry from unknown to notElementary (recorded in ADR 0007)",
             tower=[["exp", "x"], ["exp", ["^", "x", "2"]],
                    ["exp", ["-", ["/", ["*", "-1", ["^", "x", "2"]], "2"],
                             ["/", "t1", ["*", ["-", "1", ["*", "2", "x"]], "t2"]]]]],
             f="t3"),
        dict(id="H-log-over-exp", f_sympy="log(exp(x) + 1)*exp(x)/(exp(x) + 1)",
             expected="integral", source=src, note="a log step over an exp step (P11b)",
             antiderivative="log(exp(x) + 1)**2/2"),
        dict(id="H-log-over-exp-ne", f_sympy="log(exp(x) + 1)", expected="notElementary",
             strength="presumed", source=src, note="∫ log(e^x + 1) = -Li2(-e^x), a "
             "dilogarithm (presumed, not a proof of non-elementarity)"),
    ]


ELEMENTARY = {"exp", "log", "atan", "atanh", "asin", "acos", "asinh", "acosh", "acot", "acoth",
              "sin", "cos", "tan", "sinh", "cosh", "tanh", "coth", "sech", "csch", "asec", "acsc",
              "asech", "acsch", "sec", "csc", "cot", "Abs"}


def split_top(s):
    s = s[1:-1]
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        if ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    parts.append(cur.strip())
    return parts


def rational_floats(e):
    """Replace floats with short decimal expansions by exact rationals."""
    reps = {}
    for fl in e.atoms(Float):
        r = nsimplify(fl, rational=True)
        if abs(float(r) - float(fl)) > 1e-15 or r.q > 10**6:
            raise Reject(f"float {fl}")
        reps[fl] = r
    return e.xreplace(reps), bool(reps)


def rubi_entries(rubi_dir):
    files = [("2.3 Exponential functions.m", "R-exp"), ("3.5 Logarithm functions.m", "R-log")]
    out = []
    for fname, tag in files:
        for lineno, ln in enumerate(open(Path(rubi_dir) / fname, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            try:
                f = parse_mathematica(p[0])
                F = parse_mathematica(p[3])
            except Exception:  # noqa: BLE001
                continue
            if f.free_symbols != {x}:
                continue
            out.append(dict(id=f"{tag}-{lineno}", source=f"Rubi test suite, {fname}, line {lineno}",
                            f_sympy=str(f), rubi_integrand=p[0], rubi_antiderivative=p[3],
                            antiderivative=str(F), note=""))
    return out


def rubi_no_result(F, f=None):
    """Rubi's test files write `0` as the antiderivative when Rubi returns no result (e.g.
    `{Sqrt[3 - x + 2*x^2]/(2 + 3*x + 5*x^2)^(3/2), x, 0, 0}`). That is "no result", not an
    elementary answer. An integrand that is itself `0` (if `f` is given) legitimately has `0`."""
    return F == 0 and (f is None or f != 0)


def rubi_expected(F, f=None):
    """Rubi's expectation: `integral` (an elementary antiderivative), `notElementary` (presumed,
    from a special function), or `noResult` (Rubi's `0`: no expectation; `rubi_no_result`)."""
    if rubi_no_result(F, f):
        return ("noResult", None, [])
    funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
    special = funcs - ELEMENTARY
    return ("notElementary", "presumed", sorted(special)) if special else ("integral", None, [])


# ---------------------------------------------------------------------------

def finish(entry):
    """Child-process work for one entry: convert, and check the expected answer."""
    f = sympify(entry["f_sympy"], locals={"x": x})
    f, had_float = rational_floats(f)
    if f.has(*HYPERBOLIC):
        # in the exp/log class once written with e^x (review L-1); SymPy's tower builder
        # does not do this rewrite itself
        f = f.rewrite(exp)
        entry["note"] = (entry["note"] + "; " if entry["note"] else "") + \
            "hyperbolic functions written with exp"
    if had_float:
        entry["note"] = (entry["note"] + "; " if entry["note"] else "") + "floats written as fractions"
    if "tower" in entry:
        gens = []
        for kind, e in entry["tower"]:
            a = tree_expr(e, gens)
            gens.append(exp(a) if kind == "exp" else log(a))
        f = tree_expr(entry["f"], gens)
        entry.update(tower_desc=tower_desc(entry["tower"]), f_exact=str(f))
    else:
        tower, ftree, _, _ = convert(f)
        entry.update(tower=tower, f=ftree, tower_desc=tower_desc(tower), f_exact=str(f))
    if "rubi_antiderivative" in entry:
        F = sympify(entry["antiderivative"], locals={"x": x})
        exp_, strength, special = rubi_expected(F, f)
        if exp_ == "noResult":
            raise ValueError(f"{entry['id']}: Rubi has no result (antiderivative 0); no expectation")
        entry["expected"] = exp_
        if exp_ == "integral":
            F, _ = rational_floats(F)
            entry["strength"] = "verified" if check_antiderivative(F, f) else "unverified"
        else:
            entry["strength"] = "presumed"
            entry["note"] = (entry["note"] + "; " if entry["note"] else "") + \
                "Rubi's answer uses " + ", ".join(special)
    elif "antiderivative" in entry:
        F = sympify(entry["antiderivative"], locals={"x": x})
        if not check_antiderivative(F, f):
            raise Reject("the source's antiderivative fails the numeric check")
        entry["strength"] = "verified"
    return entry


# ---------------------------------------------------------------------------
# Expressions (ADR 0008 S6): the source integrand as a JSON tree with sugar, for
# `expcorpus expr` (Scripts/ExpCorpus.lean parseSugar; the sugar is Risch.Build.desugar)

# Hand-built towers encode what the expression must say (ADR 0008, "Rule 14", L-4): x e^x and
# e^x/x are written over exp(x + log x), so that the builder gives the hand tower.
EXPR_HAND = {
    "H-exp-x-plus-logx": ["exp", ["+", "x", ["log", "x"]]],
    "H-exp-x-plus-logx-ne": ["*", ["exp", ["+", "x", ["log", "x"]]], ["^", "x", "-2"]],
}
SUGAR_FNS = {sinh: "sinh", cosh: "cosh", tanh: "tanh", coth: "coth", sech: "sech", csch: "csch"}


def sugar_tree(e):
    """SymPy expression (parsed without evaluation) -> JSON tree with sugar. Purely syntactic:
    every rewrite is the Lean parser's (Risch.Build.desugar)."""
    if e == x:
        return "x"
    if e is E:
        return ["exp", "1"]
    if isinstance(e, Float):
        d = repr(float(e))
        if "e" in d or "inf" in d or "nan" in d:
            raise Reject(f"float {e} is not a short decimal")
        return d
    if e.is_Rational:
        return str(Rational(e))
    if isinstance(e, Add):
        return ["+"] + [sugar_tree(a) for a in e.args]
    if isinstance(e, Mul):
        return ["*"] + [sugar_tree(a) for a in e.args]
    if isinstance(e, Pow):
        c = e.exp.doit()
        if isinstance(c, Float):
            c = nsimplify(c, rational=True)
        if c.is_Rational:
            return ["^", sugar_tree(e.base), str(Rational(c))]
        return ["^", sugar_tree(e.base), sugar_tree(e.exp)]
    if e.func == exp:
        return ["exp", sugar_tree(e.args[0])]
    if e.func == log and len(e.args) == 1:
        return ["log", sugar_tree(e.args[0])]
    if e.func in SUGAR_FNS:
        return [SUGAR_FNS[e.func], sugar_tree(e.args[0])]
    raise Reject(f"function {e.func.__name__} has no exp/log sugar")


def add_expr(entry):
    """Set entry["expr"], or entry["expr_skip"] with the reason."""
    entry.pop("expr", None)
    entry.pop("expr_skip", None)
    if entry["id"] in EXPR_HAND:
        entry["expr"] = EXPR_HAND[entry["id"]]
        return entry
    try:
        entry["expr"] = sugar_tree(sympify(entry["f_sympy"], locals={"x": x}, evaluate=False))
    except Reject as err:
        entry["expr_skip"] = str(err)
    return entry


def exprs_only():
    """Add `expr` to the committed corpus files, keeping every other field (no regeneration)."""
    for name in ("explog.json", "explog_excluded.json"):
        path = ROOT / "corpus" / name
        entries = [add_expr(e) for e in json.loads(path.read_text())]
        path.write_text(json.dumps(entries, indent=1) + "\n")
        skipped = [e for e in entries if "expr_skip" in e]
        print(f"{name}: {len(entries) - len(skipped)} expressions, {len(skipped)} skipped",
              file=sys.stderr)
        for e in skipped:
            print(" ", e["id"], e["expr_skip"], file=sys.stderr)


def selftest():
    """Negative controls for the antiderivative check (CLAUDE.md rules 9, 9b), and the honest
    controls it once failed (R-exp-1198, huge values)."""
    F3, f3 = exp(exp(exp(x))), exp(x + exp(x) + exp(exp(x)))
    cases = [("honest e^x(1+x)", x*exp(x), exp(x)*(1 + x), True),
             ("F + x", x*exp(x) + x, exp(x)*(1 + x), False),
             ("2F", 2*x*exp(x), exp(x)*(1 + x), False),
             ("F = 0 for f != 0 (degenerate)", Integer(0), exp(x)*(1 + x), False),
             ("honest e^(e^(e^x)) (huge values)", F3, f3, True),
             ("e^(e^(e^x)) * (1 + 1e-15)", F3 * (1 + Rational(1, 10**15)), f3, False),
             ("e^(e^(e^x)) + x (additive error; seen at the small point x = 0.37)",
              F3 + x, f3, False),
             ("0/0 (NaN) antiderivative", (log(x) - log(x))/(x - x), 1/x**2, False),
             ("1/0 (infinite) antiderivative", 1/(x - x), 1/x**2, False)]
    bad = [n for n, F, f, want in cases if check_antiderivative(F, f) != want]
    for n in bad:
        print("SELFTEST FAIL", n, file=sys.stderr)
    return not bad


def main():
    if sys.argv[1:] == ["--exprs-only"]:
        return exprs_only()
    keep = "--keep-existing" in sys.argv
    args = [a for a in sys.argv[1:] if a != "--keep-existing"]
    if len(args) != 1:
        sys.exit("usage: make_expcorpus.py [--keep-existing] RUBI_DIR | --exprs-only")
    sys.argv = [sys.argv[0]] + args
    old = {}
    if keep:
        # entries already in corpus/explog.json are kept as committed (one entry's generator
        # varies between runs, see below); only `tower_desc` is recomputed, from the tower
        old = {e["id"]: e for e in json.loads((ROOT / "corpus" / "explog.json").read_text())}
    if not selftest():
        sys.exit("selftest failed")
    print("selftest: antiderivative check controls ok", file=sys.stderr)
    cands = exit_entries() + hand_entries() + bronstein_entries() + sympy_entries() + rubi_entries(sys.argv[1])
    corpus, excluded = [], []
    for e in cands:
        if e["id"] in old:
            o = old[e["id"]]
            o["tower_desc"] = tower_desc(o["tower"])
            corpus.append(o)
            continue
        st, res = limited(finish, e)
        if st == "ok":
            corpus.append(res)
        else:
            excluded.append(dict(id=e["id"], source=e["source"], f_sympy=e["f_sympy"],
                                 reason=f"{st}: {res}" if res else st))
        print(e["id"], st, (res if st != "ok" else res["expected"] + "/" + res["strength"]),
              file=sys.stderr)
    corpus = [add_expr(e) for e in corpus]
    excluded = [add_expr(e) for e in excluded]
    (ROOT / "corpus" / "explog.json").write_text(json.dumps(corpus, indent=1) + "\n")
    (ROOT / "corpus" / "explog_excluded.json").write_text(json.dumps(excluded, indent=1) + "\n")
    print(f"{len(corpus)} entries, {len(excluded)} excluded", file=sys.stderr)


if __name__ == "__main__":
    # SymPy's DifferentialExtension picks e^x or e^{-x} as the generator depending on set
    # iteration order, i.e. on the hash seed; fixing the seed made 16 of 17 such entries stable
    # (2026-11-05). One (R-exp-1162) still varies between runs, so the committed
    # corpus/explog.json, not a fresh generation, is the reference input of the results.
    if os.environ.get("PYTHONHASHSEED") != "0":
        os.execve(sys.executable, [sys.executable] + sys.orig_argv[1:],
                  {**os.environ, "PYTHONHASHSEED": "0"})
    mp.set_start_method("fork")
    main()
