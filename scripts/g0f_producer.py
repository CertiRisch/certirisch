"""ADR 0031 (G0-F), F5: the untrusted G0-F producer.

From a Rubi integrand (Mathematica text) to the Lean input and certificate of the draft's
`runG0F` (`Risch/G0F/Defs.lean`):
1. translate: ADR 0009's unevaluated parser, then a syntactic translation to `RExpr`: every
   power `b^{p/q}` (q ≥ 2, in lowest terms) becomes `pow (root i) |p|` (inverted if p < 0), with
   node `i = (b, q)`; one node per distinct (b as written, q). Nothing is combined.
2. the radical algebra `A` (a mirror of the draft's `AW` arithmetic, sympy coefficients), the
   bases and the integrand's value, and the inverse witnesses (Cayley–Hamilton in `A`);
3. the integrand's characteristic polynomial `N(w)` over ℚ(x) by iterated resultants, its
   distinct irreducible factors `F_j` (each branch class);
4. for each factor, `X_j(s)`, `W_j(s)` (paths A, D, E as in the spike's param71.py) and a
   coordinate `s = Σ c_i(x) wⁱ` by undetermined coefficients.

Usage: imported by scripts/g0f_produce_one.py (one entry per child process, under proclimit:
600 s, 6 GB; ADR 0031 T7); `python -I scripts/g0f_producer.py --selftest`.
"""
import sys
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0q_frontend as G  # noqa: E402

x = G.x
t = G.t
s = sp.Symbol("s")
w = sp.Symbol("w")


class Refuse(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# 1. translation
# ---------------------------------------------------------------------------------------------

def _rat(e):
    v = G._exp_value(e)
    return v


class Translator:
    def __init__(self):
        self.nodes = []          # list of (base RExpr, q)
        self.keys = {}           # (srepr(base sympy), q) -> index

    def node(self, base, q):
        key = (sp.srepr(base), q)
        if key not in self.keys:
            b = self.go(base)
            self.keys[key] = len(self.nodes)
            self.nodes.append((b, q))
        return self.keys[key]

    def go(self, e):
        if e == x:
            return ("x",)
        c = G._const(e)
        if c is not None:
            return ("rat", sp.Rational(c))
        if isinstance(e, sp.Add):
            out = self.go(e.args[0])
            for a in e.args[1:]:
                out = ("add", out, self.go(a))
            return out
        if isinstance(e, sp.Mul):
            out = self.go(e.args[0])
            for a in e.args[1:]:
                out = ("mul", out, self.go(a))
            return out
        if isinstance(e, sp.Pow):
            v = _rat(e.exp)
            if v is None:
                raise Refuse("non-rational exponent")
            p, q = int(v.p), int(v.q)
            if q == 1:
                body = self.go(e.base)
            else:
                body = ("root", self.node(e.base, q))
            k = abs(p)
            powd = body if k == 1 else ("pow", body, k)
            return powd if p > 0 else ("inv", powd)
        raise Refuse(f"unsupported subterm {e.func.__name__}")


# ---------------------------------------------------------------------------------------------
# 2. the algebra (mirror of the draft's AW)
# ---------------------------------------------------------------------------------------------

class Alg:
    """Elements: level 0 a sympy rational function of x; level j+1 a list (coefficients in
    T_j). Mirrors AW.add/mul/neg/isZero/toBase?/gen/const exactly (the reduction order too)."""

    def __init__(self, qs):
        self.qs = qs
        self.bs = []

    def const(self, j, a):
        return sp.cancel(a) if j == 0 else [self.const(j - 1, a)]

    def zero(self, j):
        return self.const(j, 0)

    def one(self, j):
        return self.const(j, 1)

    def coeffs(self, j, a):
        return a if isinstance(a, list) else [self.const(j, a)]

    def val0(self, a):
        return a if not isinstance(a, list) else sp.Integer(0)

    def add(self, j, a, b):
        if j == 0:
            return sp.cancel(self.val0(a) + self.val0(b))
        u, v = self.coeffs(j - 1, a), self.coeffs(j - 1, b)
        z = self.zero(j - 1)
        return [self.add(j - 1, u[i] if i < len(u) else z, v[i] if i < len(v) else z)
                for i in range(max(len(u), len(v)))]

    def neg(self, j, a):
        return sp.cancel(-self.val0(a)) if j == 0 else [self.neg(j - 1, c) for c in self.coeffs(j - 1, a)]

    def is_zero(self, j, a):
        return sp.cancel(self.val0(a)) == 0 if j == 0 else all(self.is_zero(j - 1, c) for c in self.coeffs(j - 1, a))

    def to_base(self, j, a):
        if j == 0:
            return self.val0(a)
        u = self.coeffs(j - 1, a)
        if all(self.is_zero(j - 1, c) for c in u[1:]):
            return self.to_base(j - 1, u[0] if u else self.zero(j - 1))
        return None

    def mul(self, j, a, b):
        if j == 0:
            return sp.cancel(self.val0(a) * self.val0(b))
        jj = j - 1
        u, v = self.coeffs(jj, a), self.coeffs(jj, b)
        q = self.qs[jj]
        base = self.bs[jj] if jj < len(self.bs) else self.zero(jj)
        z = self.zero(jj)
        prod = []
        for k in range(len(u) + len(v) - 1):
            acc = z
            for i in range(k + 1):
                acc = self.add(jj, acc, self.mul(jj, u[i] if i < len(u) else z,
                                                 v[k - i] if k - i < len(v) else z))
            prod.append(acc)
        wl = prod
        for _ in range(len(prod)):
            if len(wl) <= q:
                continue
            d = len(wl) - 1
            c = wl[d]
            w2 = wl[:d]
            n = max(len(w2), d - q + 1)
            wl = [(self.add(jj, w2[i] if i < len(w2) else z, self.mul(jj, c, base)) if i == d - q
                   else (w2[i] if i < len(w2) else z)) for i in range(n)]
        return wl

    def gen(self, j, i):
        if j == 0:
            return sp.Integer(0)
        return [self.zero(j - 1), self.one(j - 1)] if i == j - 1 else [self.gen(j - 1, i)]

    def npow(self, j, e, k):
        acc = self.one(j)
        for _ in range(k):
            acc = self.mul(j, acc, e)
        return acc

    def eval_poly(self, j, cs, e):
        acc = self.zero(j)
        for c in reversed(cs):
            acc = self.add(j, self.const(j, c), self.mul(j, acc, e))
        return acc


def sym_of(alg, j, a, Ts):
    """An element as a sympy expression in x and T_0..T_{j-1}."""
    if j == 0:
        return alg.val0(a)
    return sum(sym_of(alg, j - 1, c, Ts) * Ts[j - 1] ** i for i, c in enumerate(alg.coeffs(j - 1, a)))


def from_sym(alg, j, e, Ts):
    """A polynomial in T_0..T_{j-1} (coefficients rational in x), reduced into A at level j."""
    e = sp.expand(e)
    if j == 0:
        return sp.cancel(e)
    T = Ts[j - 1]
    P = sp.Poly(e, T) if e.has(T) else None
    if P is None:
        return alg.const(j, 0) if e == 0 else [from_sym(alg, j - 1, e, Ts)]
    acc = alg.zero(j)
    tj = alg.gen(j, j - 1)
    for (k,), c in P.terms():
        acc = alg.add(j, acc, alg.mul(j, [from_sym(alg, j - 1, c, Ts)], alg.npow(j, tj, k)))
    return acc


class Evaluator:
    """evalA (mirror), producing inverse witnesses (Cayley–Hamilton) in evaluation order."""

    def __init__(self, nodes):
        self.nodes = nodes
        self.alg = Alg([q for _, q in nodes])
        self.Ts = sp.symbols(f"T0:{max(1, len(nodes))}")
        self.invs = []

    def ev(self, j, e):
        A = self.alg
        k = e[0]
        if k == "x":
            return A.const(j, x)
        if k == "rat":
            return A.const(j, e[1])
        if k == "add":
            return A.add(j, self.ev(j, e[1]), self.ev(j, e[2]))
        if k == "mul":
            return A.mul(j, self.ev(j, e[1]), self.ev(j, e[2]))
        if k == "neg":
            return A.neg(j, self.ev(j, e[1]))
        if k == "pow":
            return A.npow(j, self.ev(j, e[1]), e[2])
        if k == "root":
            if e[1] >= j:
                raise Refuse("node out of range")
            return A.gen(j, e[1])
        if k == "inv":
            v = self.ev(j, e[1])
            c = A.to_base(j, v)
            if c is not None:
                if sp.cancel(c) == 0:
                    raise Refuse("inverse of zero")
                return A.const(j, 1 / c)
            u = self.inverse(j, v)
            self.invs.append((j, u))
            return u
        raise Refuse(f"bad node {k}")

    def charpoly(self, j, v):
        """The characteristic polynomial of multiplication by v on A_j, by iterated resultants."""
        vs = sym_of(self.alg, j, v, self.Ts)
        num, den = sp.fraction(sp.together(w - vs))
        R = sp.expand(num)
        for i in reversed(range(j)):
            b = sym_of(self.alg, i, self.alg.bs[i], self.Ts)
            bn, bd = sp.fraction(sp.together(b))
            rel = sp.expand(self.Ts[i] ** self.nodes[i][1] * bd - bn)
            R = sp.resultant(R, rel, self.Ts[i])
        return sp.Poly(sp.expand(R), w)

    def inverse(self, j, v):
        P = self.charpoly(j, v)
        cs = [sp.cancel(c) for c in reversed(P.all_coeffs())]   # ascending
        if sp.cancel(cs[0]) == 0:
            raise Refuse("zero divisor (no inverse)")
        # v^{-1} = -(c1 + c2 v + ... + cm v^{m-1}) / c0
        u = self.alg.eval_poly(j, [sp.cancel(-c / cs[0]) for c in cs[1:]], v)
        assert self.alg.is_zero(j, self.alg.add(j, self.alg.mul(j, u, v), self.alg.const(j, -1)))
        return u

    def run(self, f):
        A = self.alg
        for k, (b, q) in enumerate(self.nodes):
            A.bs.append(self.ev(k, b))
        K = len(self.nodes)
        e = self.ev(K, f)
        return e


# ---------------------------------------------------------------------------------------------
# 3-4. factors and their parametrizations
# ---------------------------------------------------------------------------------------------

def factors_of(ev, e):
    K = len(ev.nodes)
    N = ev.charpoly(K, e)
    Nn = sp.Poly(sp.numer(sp.together(N.as_expr())), w, x)
    out = []
    for f, _ in sp.factor_list(Nn.as_expr(), w, x)[1]:
        if not f.has(w):
            continue
        P = sp.Poly(f, w)
        lc = P.LC()
        out.append([sp.cancel(c / lc) for c in reversed(P.all_coeffs())])
    # check the product annihilates e in A (mirror)
    acc = ev.alg.one(K)
    for F in out:
        acc = ev.alg.mul(K, acc, ev.alg.eval_poly(K, F, e))
    assert ev.alg.is_zero(K, acc), "product of factors does not annihilate"
    return out


def deg_rf(e, v):
    n, d = sp.fraction(sp.cancel(e))
    return max(sp.degree(n, v) if n.has(v) else 0, sp.degree(d, v) if d.has(v) else 0)


def Fexpr(F):
    return sum(c * w ** i for i, c in enumerate(F))


def param_factor(F, steps_phi=None):
    """(X(s), W(s)) with F(X, W) = 0 and deg X = deg F, or None. Paths A, D, then E."""
    n = len(F) - 1
    Fe = Fexpr(F)
    cands = []
    nz = [i for i, c in enumerate(F) if sp.cancel(c) != 0]
    if len(nz) == 2 and nz[0] == 0:
        a = sp.cancel(-F[0] / F[n])
        try:
            cA, Xa, Ya = G.parametrize(n, a)
            sv = list(Xa.free_symbols)[0]
            cands.append((sp.cancel(Xa.subs(sv, s)), sp.cancel(Ya.subs(sv, s)), "A", [sp.cancel(sp.sympify(c)) for c in cA]))
        except G.Refuse:
            pass
    num = sp.numer(sp.together(Fe))
    if sp.degree(num, x) == 1:
        c1, c0 = sp.Poly(num, x).all_coeffs()
        cands.append((sp.cancel((-c0 / c1).subs(w, s)), s, "D", None))
    for phi in (steps_phi or []):
        numt = sp.numer(sp.together(Fe.subs(x, phi)))
        for fac, _ in sp.factor_list(sp.Poly(numt, w, t, domain="QQ"))[1]:
            fe = fac.as_expr()
            if not fe.has(w) or not fe.has(t):
                continue
            Pw = sp.Poly(fe, w)
            if len([c for c in Pw.all_coeffs() if c != 0]) == 2 and Pw.coeff_monomial(1) != 0:
                m = Pw.degree()
                a = sp.cancel(-Pw.coeff_monomial(1) / Pw.LC()).subs(t, x)
                try:
                    _, Ta, Wa = G.parametrize(m, a)
                except G.Refuse:
                    continue
                sv = list(Ta.free_symbols)[0]
                cands.append((sp.cancel(phi.subs(t, Ta.subs(sv, s))), sp.cancel(Wa.subs(sv, s)), "E", None))
            elif sp.degree(fe, t) == 1:
                c1, c0 = sp.Poly(fe, t).all_coeffs()
                cands.append((sp.cancel(phi.subs(t, (-c0 / c1).subs(w, s))), s, "E", None))
    for X, W, path, cd in cands:
        if sp.cancel(Fe.subs({x: X, w: W})) == 0 and deg_rf(X, s) == n:
            if cd is not None:
                cd = (cd + [sp.Integer(0)] * n)[:n]
                if sp.cancel(sum(cd[i].subs(x, X) * W ** i for i in range(n)) - s) != 0:
                    cd = None
            if cd is None and sp.cancel(W - s) == 0:
                cd = [sp.Integer(0), sp.Integer(1)] + [sp.Integer(0)] * (n - 2)
            return X, W, path, cd
    return None


def coord_of(n, X, W, maxdeg=24):
    """c_0..c_{n-1} in ℚ(x) with s = Σ c_i(X) W^i, by undetermined coefficients (common
    denominator d(x) of degree ≤ D, numerators of degree ≤ D)."""
    for D in range(0, maxdeg + 1, 2):
        dc = sp.symbols(f"d0:{D + 1}")
        pc = [sp.symbols(f"p{i}_0:{D + 1}") for i in range(n)]
        d = sum(c * x ** k for k, c in enumerate(dc))
        ps = [sum(c * x ** k for k, c in enumerate(pc[i])) for i in range(n)]
        expr = s * d.subs(x, X) - sum(ps[i].subs(x, X) * W ** i for i in range(n))
        num = sp.numer(sp.together(expr))
        eqs = sp.Poly(sp.expand(num), s).coeffs()
        unknowns = list(dc) + [c for row in pc for c in row]
        sol = sp.linsolve(eqs, unknowns)
        if not sol:
            continue
        for vals in sol:
            free = set().union(*[getattr(v, "free_symbols", set()) for v in vals]) & set(unknowns)
            # pick free parameters: set one d-coefficient free param to 1, the rest 0
            for choice in range(len(unknowns)):
                sub = {}
                for i, u in enumerate(sorted(free, key=str)):
                    sub[u] = 1 if i == choice else 0
                vv = [sp.sympify(v).subs(sub) for v in vals]
                dval = sum(vv[k] * x ** k for k in range(D + 1))
                if sp.expand(dval) == 0:
                    continue
                cs = [sp.cancel(sum(vv[D + 1 + i * (D + 1) + k] * x ** k for k in range(D + 1)) / dval)
                      for i in range(n)]
                if sp.cancel(sum(cs[i].subs(x, X) * W ** i for i in range(n)) - s) == 0:
                    return cs
                if not free:
                    break
    return None


def coord_fast(n, X, W):
    """c_0..c_{n-1} in ℚ(x) with s = Σ c_i(X) W^i, by linear algebra over K = ℚ(x) in
    K[S]/(M), M(S) = Xnum(S) − x·Xden(S) (the minimal polynomial of s over K when deg X = n)."""
    K = sp.QQ.frac_field(x)
    S = sp.Symbol("S")
    Xn, Xd = sp.fraction(sp.cancel(X.subs(s, S)))
    M = sp.Poly(sp.expand(Xn - x * Xd), S, domain=K)
    if M.degree() != n:
        return None
    Wn, Wd = sp.fraction(sp.cancel(W.subs(s, S)))
    Wn, Wd = sp.Poly(Wn, S, domain=K), sp.Poly(Wd, S, domain=K)
    inv, _, g = sp.gcdex(Wd, M)
    if g.degree() != 0:
        return None
    Wm = (Wn * inv * (1 / g.LC())).rem(M)
    cols, P = [], sp.Poly(1, S, domain=K)
    for j in range(n):
        cv = [P.coeff_monomial(S ** i) for i in range(n)]
        cols.append(cv)
        P = (P * Wm).rem(M)
    A = sp.Matrix(n, n, lambda i, j: K.to_sympy(cols[j][i]))
    rhs = sp.Matrix([1 if i == 1 else 0 for i in range(n)]) if n > 1 else None
    if n == 1:
        # s itself is in K? only if deg X = 1: s = (x·Xd − ...) — solve M linear
        a1, a0 = M.all_coeffs()
        return [sp.cancel(K.to_sympy(-a0 / a1))]
    c = A.LUsolve(rhs)
    cs = [sp.cancel(v) for v in c]
    if sp.cancel(sum(cs[i].subs(x, X) * W ** i for i in range(n)) - s) != 0:
        return None
    return cs


def produce(text, steps_phi=None):
    """Mathematica text -> (nodes, f, invs, factors) or Refuse."""
    from sympy.parsing.mathematica import parse_mathematica
    with sp.evaluate(False):
        f = parse_mathematica(text)
    f = f.subs(sp.Symbol("x"), x) if sp.Symbol("x") != x else f
    tr = Translator()
    fe = tr.go(f)
    return produce_input(tr.nodes, fe, steps_phi)


def input_from_json(j):
    """ADR 0031 amendment R, RF-2: `toG0F e` as Lean prints it (JSON: nodes `[[base, q], …]` and the
    integrand `f`, each RExpr as `["x"]`, `["rat", "p/q"]`, `["add", a, b]`, `["mul", a, b]`,
    `["neg", a]`, `["inv", a]`, `["pow", a, k]`, `["root", i]`) -> (nodes, fe) in this file's form."""
    def tup(t):
        k = t[0]
        if k == "x":
            return ("x",)
        if k == "rat":
            return ("rat", sp.Rational(t[1]))
        if k in ("add", "mul"):
            return (k, tup(t[1]), tup(t[2]))
        if k in ("neg", "inv"):
            return (k, tup(t[1]))
        if k == "pow":
            return ("pow", tup(t[1]), int(t[2]))
        if k == "root":
            return ("root", int(t[1]))
        raise Refuse(f"bad input node {k}")
    return [(tup(b), int(q)) for b, q in j["nodes"]], tup(j["f"])


def produce_input(nodes, fe, steps_phi=None):
    """The certificate for a given input (nodes, f): the router's `toG0F e` (amendment R, RF-2) or
    the translation above. -> (nodes, f, invs, factors) or Refuse."""
    ev = Evaluator(nodes)
    e = ev.run(fe)
    Fs = factors_of(ev, e)
    facs = []
    for F in Fs:
        pr = param_factor(F, steps_phi)
        if pr is None:
            raise Refuse(f"no parametrization for a factor of degree {len(F) - 1}")
        X, W, path, cd = pr
        if cd is None:
            cd = coord_fast(len(F) - 1, X, W)
        if cd is None:
            cd = coord_of(len(F) - 1, X, W)
        if cd is None:
            raise Refuse("no coordinate found")
        facs.append((F, cd, X, W, path))
    return nodes, fe, ev.invs, facs


# ---------------------------------------------------------------------------------------------
# Lean emission
# ---------------------------------------------------------------------------------------------

def lv(e):
    """A rational function of x (or s) as a `Lvl 0` term (x and s both read as `Lvl.x 0`)."""
    e = sp.cancel(sp.sympify(e).subs({x: t, s: t}))
    return G.lean_lvl(e, 0, [])


def lexpr(e):
    k = e[0]
    if k == "x":
        return ".x"
    if k == "rat":
        q = sp.Rational(e[1])
        return f"(.rat (({q.p} : ℚ) / {q.q}))" if q.q != 1 else f"(.rat ({q.p} : ℚ))"
    if k in ("add", "mul"):
        return f"(.{k} {lexpr(e[1])} {lexpr(e[2])})"
    if k in ("neg", "inv"):
        return f"(.{k} {lexpr(e[1])})"
    if k == "pow":
        return f"(.pow {lexpr(e[1])} {e[2]})"
    if k == "root":
        return f"(.root {e[1]})"
    raise ValueError(k)


def law(j, a):
    if j == 0:
        return f"(.c ({lv(a if not isinstance(a, list) else 0)}))"
    cs = a if isinstance(a, list) else None
    if cs is None:
        return f"(.c ({lv(a)}))"
    return "(.p [" + ", ".join(law(j - 1, c) for c in cs) + "])"


def lean_problem(name, nodes, fe, invs, facs):
    ns = ", ".join(f"⟨{lexpr(b)}, {q}⟩" for b, q in nodes)
    inv_s = ", ".join(law(j, u) for j, u in invs)
    fa_s = []
    for F, cd, X, W, _ in facs:
        fa_s.append("⟨[" + ", ".join(lv(c) for c in F) + "], [" + ", ".join(lv(c) for c in cd) +
                    f"], {lv(X)}, {lv(W)}⟩")
    return (f"def {name}I : G0FInput := ⟨[{ns}], {lexpr(fe)}⟩\n"
            f"def {name}C : G0FCert := ⟨[{inv_s}], [{', '.join(fa_s)}]⟩")


if __name__ == "__main__" and "--selftest" in sys.argv:
    for txt in ["Sqrt[x]*Sqrt[4*x]", "Sqrt[1 + Sqrt[x]]", "1/Sqrt[1 + Sqrt[x]]",
                "(1 + x)^(1/4)/(1 - x)^(1/4)*x^2"]:
        nodes, fe, invs, facs = produce(txt, [t ** 2])
        print(txt, "| nodes", len(nodes), "| invs", len(invs), "| factors",
              [(len(F) - 1, p) for F, _, _, _, p in facs])
        print(lean_problem("E", nodes, fe, invs, facs)[:300])
