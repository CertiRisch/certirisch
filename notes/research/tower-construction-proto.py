"""Prototype (untrusted, research only): build a regular exp/log tower over Q(x) from an
expression, rewriting irregular steps by the structure-theorem witnesses, and report a new
constant or an algebraic relation where the rewriting cannot stay inside constants Q.

Not the design's verified builder: SymPy does the algebra and nothing is proved. It exists to
classify examples for notes/research/tower-construction-scope.md.

Usage: ~/venvs/risch/bin/python -I notes/research/tower-construction-proto.py          (examples)
       ~/venvs/risch/bin/python -I notes/research/tower-construction-proto.py --corpus FILE
"""
import json
import sys
from math import gcd
from pathlib import Path

from sympy import (Add, Integer, Mul, Pow, Rational, Symbol, cancel, exp, fraction, log,
                   lcm, linsolve, Function, nsimplify, Poly, symbols, sympify, together, E)

x = Symbol("x")


class Ex(Function):
    """exp without SymPy's automatic merging (Mul combines exp powers)."""
    nargs = 1


class Report(Exception):
    pass


class Builder:
    def __init__(self):
        self.gens = []    # (symbol, kind, arg) ; arg is in x and earlier gens
        self.memo = {}    # syntactic subterm -> value (expression in x and gens)
        self.dts = []     # derivative of each generator

    def D(self, e):
        r = e.diff(x)
        for (t, kind, a), dt in zip(self.gens, self.dts):
            r += e.diff(t) * dt
        return cancel(r)

    def add_gen(self, kind, a):
        t = Symbol(f"t{len(self.gens) + 1}")
        self.dts.append(cancel(self.D(a) / a) if kind == "log" else cancel(self.D(a) * t))
        self.gens.append((t, kind, a))
        return t

    def theta(self, j):
        t, kind, a = self.gens[j]
        return t if kind == "log" else a

    def rad(self, j):
        t, kind, a = self.gens[j]
        return a if kind == "log" else t

    def w(self, j):
        return cancel(self.D(self.theta(j)))

    def span(self, target):
        """r in Q^n with target = sum r_j w_j, or None."""
        n = len(self.gens)
        if n == 0:
            return [] if cancel(target) == 0 else None
        rs = symbols(f"r0:{n}")
        num, _ = fraction(together(target - sum(r * self.w(j) for j, r in enumerate(rs))))
        gs = [x] + [g[0] for g in self.gens]
        coeffs = Poly(num.expand(), *gs).coeffs()
        sol = linsolve(coeffs, rs)
        if not sol:
            return None
        (s,) = sol
        s = [v.subs({r: 0 for r in rs}) for v in s]  # any particular solution
        return [Rational(v) for v in s]

    def value(self, e):
        if e in self.memo:
            return self.memo[e]
        if e == x or e.is_Rational:
            v = e
        elif isinstance(e, Add):
            v = Add(*[self.value(a) for a in e.args])
        elif isinstance(e, Mul):
            v = Mul(*[self.value(a) for a in e.args])
        elif isinstance(e, Pow) and e.exp.is_Integer:
            b = self.value(e.base)
            if cancel(b) == 0 and e.exp < 0:
                raise Report(f"undefined: 1/0 at {e}")
            v = b ** e.exp
        elif isinstance(e, Pow):  # a^c = exp(c log a)
            v = self.value(exp(Mul(e.exp, log(e.base, evaluate=False), evaluate=False), evaluate=False))
        elif e.func in (exp, Ex):
            v = self.exp_step(e, cancel(self.value(e.args[0])))
        elif e.func == log:
            v = self.log_step(e, cancel(self.value(e.args[0])))
        else:
            raise Report(f"not exp/log: {e.func}")
        v = cancel(v)
        self.memo[e] = v
        return v

    def log_step(self, e, u):
        if u == 0:
            raise Report(f"undefined: log 0 at {e}")
        r = self.span(cancel(self.D(u) / u))
        if r is None:
            return self.add_gen("log", u)
        N = lcm([Integer(1)] + [ri.q for ri in r])
        k = [int(N * ri) for ri in r]
        kappa = cancel(u ** N / Mul(*[self.rad(j) ** k[j] for j in range(len(k))]))
        if not kappa.is_Rational:
            raise Report(f"internal: kappa {kappa} not rational at {e}")
        rhs = Add(*[r[j] * self.theta(j) for j in range(len(r))])
        if kappa == 1:
            return rhs
        raise Report(f"newConstant: log {e.args[0]} = {rhs} + log({kappa})/{N}"
                     f"  [u^{N} = {kappa} * prod rad^k]")

    def exp_step(self, e, b):
        r = self.span(self.D(b))
        if r is None:
            return self.add_gen("exp", b)
        N = int(lcm([Integer(1)] + [ri.q for ri in r]))
        k = [int(N * ri) for ri in r]
        q = cancel(N * b - Add(*[k[j] * self.theta(j) for j in range(len(k))]))
        if not q.is_Rational:
            raise Report(f"internal: q {q} not rational at {e}")
        if q != 0:
            raise Report(f"newConstant: exp({e.args[0]})^{N} = exp({q}) * "
                         f"{Mul(*[self.rad(j) ** k[j] for j in range(len(k))])}")
        if N == 1:
            return Mul(*[self.rad(j) ** k[j] for j in range(len(k))])
        bad_log = [j for j in range(len(k)) if self.gens[j][1] == "log" and k[j] % N]
        if bad_log:
            raise Report(f"algebraic: exp({e.args[0]})^{N} = "
                         f"{Mul(*[self.rad(j) ** k[j] for j in range(len(k))])}")
        resc = {j: N // gcd(N, k[j]) for j in range(len(k))
                if self.gens[j][1] == "exp" and k[j] % N}
        raise Rescale(resc, self)


class Rescale(Exception):
    def __init__(self, resc, B):
        self.resc = resc
        self.B = B


def desugar(e):
    """Sugar, before building: log(a^c) = c log a for rational c (law L on a > 0), then
    a^c = exp(c log a) for non-integer c, and exp as the non-merging Ex."""
    if e.is_Atom:
        return e
    args = [desugar(a) for a in e.args]
    if e.func == log and isinstance(e.args[0], Pow) and e.args[0].exp.doit().is_Rational:
        # needs the base a > 0: a positivity obligation (the design's domain list)
        return Mul(e.args[0].exp.doit(), log(desugar(e.args[0].base), evaluate=False),
                   evaluate=False)
    if isinstance(e, Pow) and not e.exp.is_Integer:
        return Ex(Mul(args[1], log(args[0], evaluate=False), evaluate=False))
    if e.func == exp:
        return Ex(args[0])
    return e.func(*args, evaluate=False)


def build(f, fuel=6):
    """Restart with exp(b_j) written as exp(b_j/m)^m (law E(a) = E(a/m)^m) on a rescale."""
    f = desugar(sympify(f, locals={"x": x}, evaluate=False))
    for _ in range(fuel):
        B = Builder()
        try:
            v = B.value(f)
            return ("ok", [(str(t), k, str(a)) for t, k, a in B.gens], str(v))
        except Report as rep:
            return ("report", str(rep))
        except Rescale as rs:
            # find the syntactic exp subterms whose value is the rescaled generator
            reps = {}
            for sub, val in rs.B.memo.items():
                for j, m in rs.resc.items():
                    if val == rs.B.gens[j][0] and sub.func in (exp, Ex):
                        reps[sub] = Pow(Ex(sub.args[0] / m), m, evaluate=False)
            f = f.xreplace(reps)
    return ("report", "fuel exhausted")


EXAMPLES = [
    # (label, expression, expected class)
    ("regular: log x, log(x+1)", "log(x)*log(x+1)", "ok"),
    ("regular: e^x, e^(x^2)", "exp(x)+exp(x**2)", "ok"),
    ("regular: x^x", "exp(x*log(x))", "ok"),
    ("regular: e^(x+1) alone", "exp(x+1)", "ok"),
    ("rewrite: log(x^2) over log x", "log(x)+log(x**2)", "ok"),
    ("rewrite: log x over log(x^2)", "log(x**2)+log(x)", "ok"),
    ("rewrite: log(x^2+2x+1) over log(x+1)", "log(x+1)+log(x**2+2*x+1)", "ok"),
    ("rewrite (rational r): log(x+1) over log(x^2+2x+1)", "log(x**2+2*x+1)+log(x+1)", "ok"),
    ("rewrite: e^(2x) over e^x", "exp(x)+exp(2*x)", "ok"),
    ("rewrite: e^(x+x^2) over e^x, e^(x^2)", "exp(x)*exp(x**2)+exp(x+x**2)", "ok"),
    ("rewrite: exp(log x) = x", "log(x)+exp(log(x))", "ok"),
    ("rewrite: log(e^x) = x", "exp(x)+log(exp(x))", "ok"),
    ("rewrite: exp(2 log x) = x^2", "log(x)+exp(2*log(x))", "ok"),
    ("rewrite: x^x * x = exp((x+1) log x)", "exp(x*log(x))+exp((x+1)*log(x))", "ok"),
    ("rewrite: log(x e^x) over log x, e^x", "log(x)+exp(x)+log(x*exp(x))", "ok"),
    ("rewrite: log(1) = 0, exp(0) = 1", "log(1)+exp(0)+x", "ok"),
    ("rescale: e^(x/2) over e^x", "exp(x)+exp(x/2)", "ok"),
    ("rescale: e^((x+x^2)/2) over e^x, e^(x^2)", "exp(x)+exp(x**2)+exp((x+x**2)/2)", "ok"),
    ("constant: e^(x+1) over e^x", "exp(x)+exp(x+1)", "report"),
    ("constant: e^1", "exp(1)", "report"),
    ("constant: log(2x) over log x", "log(x)+log(2*x)", "report"),
    ("constant: log 2", "log(2)", "report"),
    ("constant: 2^x", "2**x", "report"),
    ("constant: log(-x) over log x", "log(x)+log(-x)", "report"),
    ("constant: e^(x/2+1) over e^x", "exp(x)+exp(x/2+1)", "report"),
    ("algebraic: sqrt x = exp(log(x)/2)", "exp(log(x)/2)", "report"),
    ("algebraic: x^(1/3) e^x", "exp(log(x)/3)*exp(x)", "report"),
    ("x under the obligation x > 0 (else |x|): exp(log(x^2)/2)", "exp(log(x**2)/2)", "ok"),
    ("undefined: log(x - x)", "log(x-x+0*x)", "report"),
]


def main():
    if "--corpus" in sys.argv:
        ex = json.loads(Path(sys.argv[-1]).read_text())
        import signal

        def alarm(*_):
            raise TimeoutError
        signal.signal(signal.SIGALRM, alarm)
        for e in ex:
            signal.alarm(20)
            try:
                res = build(e["f_sympy"])
            except TimeoutError:
                res = ("timeout",)
            except Exception as err:  # noqa: BLE001
                res = ("error", f"{type(err).__name__}: {err}"[:120])
            signal.alarm(0)
            print(e["id"], res, flush=True)
        return
    bad = 0
    for label, f, want in EXAMPLES:
        res = build(f)
        ok = res[0] == want
        bad += not ok
        print(("ok  " if ok else "FAIL"), label, "->", res)
    print("mismatches:", bad)


if __name__ == "__main__":
    main()
