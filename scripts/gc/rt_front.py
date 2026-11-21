"""GI5b root-term producer (ADR 0043; untrusted), part 1: the front end.

For a Rubi entry {f, x, n, F}: every radical B^e (B in Q[x], e non-integer rational) in f and in F is
written over *atomic radicals* a_j = M_j^(1/L_j) (M_j monic irreducible over Q), times a constant
(principal c^e, times a root of unity fixed numerically so that the atomic form agrees with the
principal branch at a base point x0).  The integrand's radicals generate a subgroup H of
G = prod Z/L_j; if H is cyclic of order n with generator b, the curve is y^n = T, y = a^b / P(x),
and f = sum g_i(x) y^i.  Rubi's F is split into an algebraic part (ignored: ADR 0032's run finds it)
and log terms c * log(w) (Log, ArcTan, ArcTanh, ArcCot, ArcCoth).

Everything here is a producer's guess: the Lean run is the check.  Usage (as a module): see roots.py.
"""
import math
import random
from functools import reduce
from fractions import Fraction

import mpmath as mp
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

x = sp.Symbol("x")


class Out(Exception):
    pass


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


def read_entry(rubi_dir, fname, line):
    ln = open(f"{rubi_dir}/{fname}", encoding="utf-8").read().split("\n")[line - 1].strip()
    p = split_top(ln)
    assert len(p) == 4 and p[1] == "x", ln[:200]
    f = parse_mathematica(p[0]).subs(sp.Symbol("x"), x)
    F = parse_mathematica(p[3]).subs(sp.Symbol("x"), x)
    return p[0], p[3], f, F


def xrads(e):
    """radicals B^q with B depending on x, q non-integer."""
    out = set()
    for p in e.atoms(sp.Pow):
        if p.base.has(x) and p.exp.is_Rational and not p.exp.is_Integer:
            out.add(p)
        elif p.base.has(x) and not p.exp.is_Rational:
            raise Out("non-rational exponent")
    for p in out:
        if any(q.base.has(x) and not q.exp.is_Integer for q in p.base.atoms(sp.Pow) if q != p):
            raise Out("nested radical")
    return out


def const_rads(e):
    return {p for p in e.atoms(sp.Pow) if not p.has(x) and p.exp.is_Rational and not p.exp.is_Integer}


class Front:
    """The atomic-radical frame of one entry."""

    def __init__(self, f, F):
        rf = xrads(f)
        if not rf:
            raise Out("integrand rational")
        if any(const_rads(p.base) for p in rf):
            raise Out("curve not over Q (an irrational constant in a radicand)")
        if f.atoms(sp.Function):
            raise Out("integrand has a function")
        rF = xrads(F)
        self.mons = []          # M_j (monic irreducible, sympy expr)
        self.L = []             # L_j
        fac = {}
        for p in rf | rF:
            B = sp.together(p.base)
            co, fl = sp.factor_list(sp.numer(B), x)
            cd, fld = sp.factor_list(sp.denom(B), x)
            if any(const_rads(sp.Poly(g, x).as_expr()) for g, _ in fl + fld):
                raise Out("irrational constant in a radicand")
            facs = []
            c = sp.Rational(co) / sp.Rational(cd)
            for g, m in [(g, m) for g, m in fl] + [(g, -m) for g, m in fld]:
                P = sp.Poly(g, x)
                c *= P.LC() ** m
                Mon = sp.expand(P.monic().as_expr())
                facs.append((Mon, m))
            fac[p] = (c, facs)
            for Mon, m in facs:
                if Mon not in self.mons:
                    self.mons.append(Mon)
                    self.L.append(1)
        for p, (c, facs) in fac.items():
            for Mon, m in facs:
                j = self.mons.index(Mon)
                q = sp.Rational(m) * p.exp
                self.L[j] = self.L[j] * int(q.q) // math.gcd(self.L[j], int(q.q))
        self.a = sp.symbols(f"a0:{len(self.mons)}")
        self.fac = fac
        self.x0 = self.base_point()
        self.amap = {}
        for p, (c, facs) in fac.items():
            vec = [0] * len(self.mons)
            for Mon, m in facs:
                j = self.mons.index(Mon)
                vec[j] += sp.Rational(m) * p.exp * self.L[j]
            rest = sp.Integer(1)
            mono = sp.Integer(1)
            for j, v in enumerate(vec):
                v = int(v)
                qj, rj = divmod(v, self.L[j])
                rest *= self.mons[j] ** qj
                mono *= self.a[j] ** rj
            cst = sp.Pow(c, p.exp) if c != 1 else sp.Integer(1)
            # root of unity so that the atomic form is the principal branch at x0
            princ = sp.N(p.subs(x, self.x0), 50)
            sub = dict(self.aval(self.x0)); sub[x] = self.x0
            atom = sp.N((cst * rest * mono).subs(sub), 50)
            ratio = complex(princ / atom)
            Lc = reduce(lambda u, v: u * v // math.gcd(u, v), self.L + [int(p.exp.q)], 1) * 2
            k = round(math.atan2(ratio.imag, ratio.real) / (2 * math.pi) * Lc) % Lc
            if abs(abs(ratio) - 1) > 1e-20 or abs(ratio - complex(sp.N(sp.exp(2 * sp.pi * sp.I * k / Lc)))) > 1e-12:
                raise Out(f"branch ratio not a root of unity: {ratio}")
            zeta = sp.exp(2 * sp.pi * sp.I * sp.Rational(k, Lc)) if k else sp.Integer(1)
            self.amap[p] = sp.nsimplify(zeta) * cst * rest * mono if k else cst * rest * mono
        self.rf = sorted(rf, key=str)
        self.fA = self.reduce(f.xreplace({p: self.amap[p] for p in rf}))
        self.FA = self.reduce(F.xreplace({p: self.amap[p] for p in rF}))

    def rad(self, B, e):
        """B^e (B rational in x, e rational) in the atomic frame, with the principal branch at x0
        (and the point x0 + 1/97, for the sign)."""
        B = sp.together(B)
        co, fl = sp.factor_list(sp.numer(B), x)
        cd, fld = sp.factor_list(sp.denom(B), x)
        c = sp.Rational(co) / sp.Rational(cd)
        vec = [sp.Integer(0)] * len(self.mons)
        rest = sp.Integer(1)
        for g, m in [(g, m) for g, m in fl] + [(g, -m) for g, m in fld]:
            P = sp.Poly(g, x)
            c *= P.LC() ** m
            Mon = sp.expand(P.monic().as_expr())
            if Mon not in self.mons:
                q = sp.Rational(m) * e
                if q.is_Integer:
                    rest *= Mon ** q
                    continue
                raise Out("a new radical outside the frame")
            j = self.mons.index(Mon)
            vec[j] += sp.Rational(m) * e * self.L[j]
        mono = sp.Integer(1)
        for j, v in enumerate(vec):
            if not v.is_Integer:
                raise Out("a radical finer than the frame")
            qj, rj = divmod(int(v), self.L[j])
            rest *= self.mons[j] ** qj
            mono *= self.a[j] ** rj
        cst = sp.Pow(c, e)
        cand = cst * rest * mono
        x1 = self.x0 + sp.Rational(1, 97)
        sub = dict(self.aval(x1)); sub[x] = x1
        princ = complex(sp.N(sp.Pow(B.subs(x, x1), e), 50))
        atom = complex(sp.N(cand.subs(sub), 50))
        ratio = princ / atom
        for k in range(1, 49):
            for j in range(k):
                z = complex(sp.N(sp.exp(2 * sp.pi * sp.I * sp.Rational(j, k))))
                if abs(ratio - z) < 1e-12:
                    return sp.nsimplify(sp.exp(2 * sp.pi * sp.I * sp.Rational(j, k))) * cand
        raise Out("branch ratio not a root of unity (new radical)")

    def reduce(self, e):
        """a_j^k with k >= L_j or k < 0 -> M_j^q a_j^r (0 <= r < L_j)."""
        def red(p):
            j = self.a.index(p.base)
            q, r = divmod(int(p.exp), self.L[j])
            return self.mons[j] ** q * p.base ** r
        return e.replace(lambda p: p.is_Pow and p.base in self.a and p.exp.is_Integer and
                         (p.exp >= self.L[self.a.index(p.base)] or p.exp < 0), red)

    def vec(self, mono):
        """exponent vector (mod L) of a monomial in the atomic radicals."""
        P = sp.Poly(mono, *self.a)
        assert len(P.terms()) == 1
        return tuple(m % L for m, L in zip(P.monoms()[0], self.L))

    def aval(self, x0):
        return {self.a[j]: sp.Pow(self.mons[j].subs(x, x0), sp.Rational(1, self.L[j])) for j in range(len(self.mons))}

    def base_point(self):
        """a rational x0 with every M_j(x0) > 0, away from roots (principal radicals are real there)."""
        cands = [sp.Rational(p, q) for q in (7, 5, 3, 11) for p in range(-40, 41)]
        random.Random(1).shuffle(cands)
        for x0 in cands:
            if all(m.subs(x, x0) > sp.Rational(1, 20) for m in self.mons):
                return x0
        for x0 in cands:
            if all(m.subs(x, x0) != 0 for m in self.mons):
                return x0
        raise Out("no base point")

    def deriv(self, e):
        """d/dx of an expression in x and the atomic radicals (a_j' = a_j M_j' / (L_j M_j))."""
        d = sp.diff(e, x)
        for j, aj in enumerate(self.a):
            d += sp.diff(e, aj) * aj * sp.diff(self.mons[j], x) / (self.L[j] * self.mons[j])
        return d

    def numval(self, e, x0, dps=40):
        sub = {x: x0}
        sub.update({self.a[j]: sp.Pow(self.mons[j].subs(x, x0), sp.Rational(1, self.L[j])) for j in range(len(self.a))})
        return complex(sp.N(e.subs(sub), dps))

    def check_identity(self):
        """F' = f at two points near x0 (atomic forms, principal atomic radicals)."""
        for dx in (sp.Rational(1, 97), sp.Rational(-1, 89)):
            x1 = self.x0 + dx
            if any(m.subs(x, x1) <= 0 for m in self.mons):
                continue
            a = self.numval(self.deriv(self.FA), x1)
            b = self.numval(self.fA, x1)
            if abs(a - b) > 1e-15 * max(1, abs(b)):
                raise Out(f"F' != f in the atomic frame at {x1}: {a} vs {b}")

    # ---- the curve
    def curve(self):
        """H = the subgroup generated by the integrand's radicals; cyclic of order n with generator b.
        y = prod p_i^(s_i) * rho(x) (a product of the integrand's own radicals, so y^n is in Q(x)),
        normalized so that y^n = T in Q[x] with exponents reduced mod n."""
        G = self.L
        vs = []
        num, den = sp.fraction(sp.together(self.fA))
        for part in (num, den):
            Pl = sp.Poly(sp.expand(part), *self.a)
            for mon in Pl.monoms():
                vs.append(tuple(m % L for m, L in zip(mon, G)))
        rvs = []
        for p in self.rf:
            m = self.amap[p]
            mono = sp.Integer(1)
            for fct in sp.Mul.make_args(m):
                if fct.has(*self.a):
                    mono *= fct
            rvs.append(self.vec(mono) if mono != 1 else tuple(0 for _ in G))
        H = {tuple(0 for _ in G)}
        frontier = list(H)
        while frontier:
            h = frontier.pop()
            for v in vs:
                t = tuple((hi + vi) % L for hi, vi, L in zip(h, v, G))
                if t not in H:
                    H.add(t)
                    frontier.append(t)
        n = len(H)
        if n == 1:
            raise Out("integrand rational after reduction")
        gens = [h for h in H if self.order(h) == n]
        if not gens:
            raise Out(f"several radicands, non-cyclic (|H| = {n})")
        self.H, self.n = H, n
        # s with sum s_i v_i = a generator (small search)
        from itertools import product as iprod
        best = None
        rng = range(-n, n + 1)
        for svec in iprod(rng, repeat=len(rvs)):
            v = tuple(sum(si * vi[j] for si, vi in zip(svec, rvs)) % G[j] for j in range(len(G)))
            if v in gens:
                key = (sum(abs(t) for t in svec), svec)
                if best is None or key < best[0]:
                    best = (key, svec, v)
        if best is None:
            raise Out("no generator as a product of the integrand's radicals")
        _, svec, b = best
        self.b = b
        yat = self.reduce(sp.prod([self.amap[p] ** si for p, si in zip(self.rf, svec)]))
        # yat = cy * Ry(x) * a^b
        mono = sp.prod([self.a[j] ** b[j] for j in range(len(G))])
        rest = sp.simplify(yat / mono)
        if rest.has(*self.a):
            raise Out("y's atomic form is not a monomial")
        Tq = sp.factor(sp.expand(rest ** n * sp.prod([self.mons[j] ** (n * b[j] // G[j]) for j in range(len(G))])))
        if Tq.free_symbols - {x} or any(not c.is_Rational for c in sp.Poly(sp.numer(sp.together(Tq)), x).coeffs()):
            raise Out(f"y^n not over Q: {Tq}")
        # normalize: y_curve = y * rho, T = Tq * rho^n polynomial with exponents < n
        num, den = sp.fraction(sp.together(Tq))
        co, fl = sp.factor_list(sp.expand(num * den ** (n - 1)), x)   # y*den: (y den)^n = num den^(n-1)
        rho = den
        T = sp.Integer(co)
        for g, m in fl:
            q, r = divmod(m, n)
            rho = rho / g ** q
            T *= g ** r
        # integer constant: reduce n-th powers out of co (keep it simple)
        self.yat = sp.simplify(yat * rho)     # atomic form of the curve's y
        self.T = sp.expand(T)
        self.rest_y = sp.simplify(self.yat / mono)   # y = rest_y * a^b
        return n, self.T

    def order(self, h):
        k, t = 1, h
        while any(t):
            t = tuple((ti + hi) % L for ti, hi, L in zip(t, h, self.L))
            k += 1
        return k

    def coset(self, v):
        for k in range(self.n):
            w = tuple((vi - k * bi) % L for vi, bi, L in zip(v, self.b, self.L))
            if not any(w):
                return k
        return None

    def to_y(self, e, y):
        """an expression in x and the atomic radicals whose monomials all lie in H, as a rational
        function of x and y (the curve's y)."""
        num, den = sp.fraction(sp.together(self.reduce(e)))
        out = []
        for part in (num, den):
            Pl = sp.Poly(sp.expand(part), *self.a)
            acc = sp.Integer(0)
            for mon, cf in Pl.terms():
                v = tuple(m % L for m, L in zip(mon, self.L))
                k = self.coset(v)
                if k is None:
                    raise Out("monomial outside the integrand's field")
                # a^mon = (a^b)^k * prod M_j^((mon_j - k b_j)/L_j);  a^b = y / rest_y
                r = sp.Integer(1)
                for j in range(len(self.a)):
                    q = mon[j] - k * self.b[j]
                    assert q % self.L[j] == 0
                    r *= self.mons[j] ** (q // self.L[j])
                acc += cf * r * (y / self.rest_y) ** k
            out.append(acc)
        return sp.together(out[0] / out[1])

    def homog(self, e):
        """e = a^v0 * h with h's monomials in H (one coset), or None."""
        Pl = sp.Poly(sp.expand(self.reduce(e)), *self.a)
        cos = set()
        v0 = None
        for mon, cf in Pl.terms():
            v = tuple(m % L for m, L in zip(mon, self.L))
            if v0 is None:
                v0 = v
            w = tuple((vi - wi) % L for vi, wi, L in zip(v, v0, self.L))
            if w not in self.H:
                return None
        return v0


FUN = {"log", "atan", "atanh", "acot", "acoth"}
ELEM = FUN | {"asin", "asinh", "acos", "acosh", "exp", "sin", "cos", "tan"}


def drop_special(F):
    """(F without its terms that contain a non-elementary function, whether any were dropped)"""
    keep, dropped = [], False
    for t in sp.Add.make_args(sp.expand(F, deep=False, mul=True, multinomial=False)):
        if any(type(fn).__name__.lower() not in ELEM for fn in t.atoms(sp.Function)):
            dropped = True
        else:
            keep.append(t)
    return sp.Add(*keep), dropped


def log_terms(Fr):
    """F (atomic frame) -> [(c, w)] with F = alg + sum c log w; alg is dropped."""
    terms = []
    for t in sp.Add.make_args(sp.expand(Fr.FA, deep=False, mul=True, multinomial=False)):
        fns = [a for a in t.atoms(sp.Function)]
        if not fns:
            continue
        if len(fns) != 1:
            raise Out(f"term with several functions: {str(t)[:80]}")
        fn = fns[0]
        name = type(fn).__name__.lower()
        if name in ("asinh", "asin"):
            pass
        elif name not in FUN:
            raise Out(f"unsupported function {name}")
        c = sp.simplify(t / fn)
        if c.has(x) or any(a in c.free_symbols for a in Fr.a):
            raise Out(f"non-constant coefficient {str(c)[:60]}")
        arg = fn.args[0]
        if name == "acot":
            name, arg = "atan", 1 / arg
        if name == "acoth":
            name, arg = "atanh", 1 / arg
        if name == "log":
            terms.append((c, arg))
        elif name == "atan":
            terms.append((c / (2 * sp.I), (1 + sp.I * arg) / (1 - sp.I * arg)))
        elif name == "atanh":
            terms.append((c / 2, (1 + arg) / (1 - arg)))
        elif name == "asinh":       # log(a + sqrt(a^2 + 1))
            if arg.has(*Fr.a):
                raise Out("asinh of an algebraic argument")
            terms.append((c, arg + Fr.rad(arg ** 2 + 1, sp.Rational(1, 2))))
        elif name == "asin":        # -i log(i a + sqrt(1 - a^2))
            if arg.has(*Fr.a):
                raise Out("asin of an algebraic argument")
            terms.append((-sp.I * c, sp.I * arg + Fr.rad(1 - arg ** 2, sp.Rational(1, 2))))
    return terms
