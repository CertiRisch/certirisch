"""ADR 0019 S4: the front end and the producer for residue-free integrands on y^n = T (n >= 3).

Untrusted (rule 9c): every output is checked by `rischSup` in Lean, which decides. From the scoping
prototype (notes/research/superelliptic-proto.py) and its triage (notes/research/v2-stage2b/
sup_triage.py), with the lead's decisions on the scoping note (2026-11-10):
- decision 2: the radicand is taken as written: a radicand with a denominator is refused;
- decision 3: `toS` inverts monomials only, so the source is emitted as sum_k (P_k/Q_k) y^k with
  P_k, Q_k polynomials in x (every inverse is of a polynomial in x);
- decision 1: no residue at infinity is computed; the run refuses a refutation with n | k deg T.

Front end (`translate`): one radical field Q(x)(y), y^N = T' (the triage's `classify`, N >= 3,
genus >= 1), the integrand reduced to sum_k a_k(x) y^k (`reduce_f`), then normalized so that T is
a squarefree polynomial (y = W y', `normalize`). Rule 3 (`crosscheck`): the emitted source, with
y the real n-th root of T (negative T only for odd n), agrees numerically with the original
integrand at sample points where every radicand is positive.

Producer (`certify`): a Bezout pair s T + t T' = 1; per component k = 1..n-1 a Hermite part h_k
with c_k = (a_k - h_k' - (k/n) h_k T'/T) T a polynomial (none: a nonzero finite residue, refused
here); then the system n T b' + k T' b = n c_k, deg b <= deg c_k + 1 - deg T: a solution, or an
inconsistency vector (a left null vector of the columns not killing the right side).
"""

from math import gcd
import random

import sympy as sp

x, Y = sp.Symbol("x"), sp.Symbol("Y")

ELEMENTARY_FUNCS = None  # set by the runner (make_expcorpus.ELEMENTARY)


class Refuse(Exception):
    """The front end or the producer refuses, with a reason."""


# --- the triage's classification (notes/research/v2-stage2b/sup_triage.py, copied; one fix: the
# radicand's constant content cT is kept (inside T when the exponents' gcd g0 is 1, else as a
# rational root), so (1 - x^2)^(1/3) is y on y^3 = 1 - x^2, not y on y^3 = x^2 - 1) -------------

def power_root(B):
    """(c, U, m): B = c * U^m with m maximal, U of content 1."""
    num, den = sp.fraction(sp.cancel(B))
    fn, fd = sp.factor_list(num, x), sp.factor_list(den, x)
    exps = [e for _, e in fn[1]] + [e for _, e in fd[1]]
    if not exps:
        return sp.Rational(fn[0], fd[0]), sp.Integer(1), 0
    m = 0
    for e in exps:
        m = gcd(m, e)
    if m == 1:                          # keep the content in U (no rational root needed)
        return sp.Integer(1), sp.cancel(B), 1
    U = sp.Mul(*[q ** (e // m) for q, e in fn[1]]) / sp.Mul(*[q ** (e // m) for q, e in fd[1]])
    c = sp.Rational(fn[0]) / sp.Rational(fd[0])
    if c < 0 and m % 2 == 1:
        c, U = -c, -U
    return c, sp.cancel(U), m


def rat_root(c, p, q):
    """c^(p/q) if rational, else None."""
    c = sp.Rational(c)
    r = sp.root(abs(c), q) if c > 0 or q % 2 else None
    if r is None or not r.is_Rational:
        return None
    return (r if c > 0 else -r) ** p


def classify(f):
    """The radical field: dict(N, T, genus, sub, radicands) or Refuse."""
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        raise Refuse("not algebraic")
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows:
        raise Refuse("rational")
    for p in pows:
        if any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)):
            raise Refuse("nested radical")
    T = None
    data = []
    for p in pows:
        c, U, m = power_root(p.base)
        if m == 0:
            raise Refuse("constant radicand")
        if T is None:
            T = U
        elif sp.cancel(U - T) != 0:
            if sp.cancel(U + T) == 0:
                c, U = c * (-1) ** m, T
            else:
                raise Refuse("several radical fields")
        data.append((p, c, m * p.exp))
    out = []
    for p, c, a in data:
        cr = rat_root(c, p.exp.p, p.exp.q)
        if cr is None:
            raise Refuse("constant radicand (number field)")
        out.append((p, cr, a))
    n = 1
    for _, _, a in out:
        n = n * a.q // gcd(n, a.q)
    h = 0
    for _, _, a in out:
        h = gcd(h, int(a * n))
    h = gcd(h, n)
    N0 = n // h
    num, den = sp.fraction(sp.cancel(T))
    fln, fld = sp.factor_list(num, x), sp.factor_list(den, x)
    fac = [(q, e) for q, e in fln[1]] + [(q, -e) for q, e in fld[1]]
    cT = sp.Rational(fln[0]) / sp.Rational(fld[0])   # T = cT * prod q^e (the triage dropped cT)
    g0 = N0
    for _, e in fac:
        g0 = gcd(g0, abs(e))
    N = N0 // g0
    Tp = sp.cancel(sp.Mul(*[q ** (e // g0) for q, e in fac]))
    if g0 == 1:
        Tp = sp.cancel(cT * Tp)                       # y^N = T itself, its content included
    sub = {}
    for p, cr, a in out:
        K = a * g0 * N
        if not K.is_Integer:
            raise Refuse("exponent bookkeeping")
        K = int(K)
        # p = cr * cT^a * Tp^(g0 a) (real roots); with g0 = 1, cT is inside Tp
        ct = 1 if g0 == 1 else rat_root(cT, a.p, a.q)
        if ct is None:
            raise Refuse("constant radicand (number field)")
        sub[p] = cr * ct * Tp ** (K // N) * Y ** (K % N)
    pts = [(int(sp.degree(q, x)), e // g0) for q, e in fac]
    einf = -(int(sp.degree(sp.fraction(Tp)[0], x)) - int(sp.degree(sp.fraction(Tp)[1], x)))
    s = sum(d * (N - gcd(N, abs(e))) for d, e in pts) + (N - gcd(N, abs(einf)))
    genus = 1 - N + sp.Rational(s, 2)
    return dict(N=N, T=Tp, genus=int(genus), sub=sub, radicands=[p.base for p in pows])


def reduce_f(f, info):
    """f = sum_k a_k(x) Y^k mod Y^N - T."""
    N, T = info["N"], info["T"]
    g = sp.together(f.xreplace(info["sub"]))
    num, den = sp.fraction(g)
    K = sp.QQ.frac_field(x)
    mod = sp.Poly(Y ** N - T, Y, domain=K)
    pn, pd = sp.Poly(num, Y, domain=K), sp.Poly(den, Y, domain=K)
    inv = sp.invert(pd, mod)
    r = (pn * inv).rem(mod)
    return [sp.cancel(r.coeff_monomial(Y ** k)) for k in range(N)]


def normalize(N, T, a):
    """(Tn, a', W): y = W y'; Tn = T / W^N a polynomial; a'_k = a_k W^k."""
    num, den = sp.fraction(sp.cancel(T))
    cn, fn = sp.factor_list(num, x)
    cd, fd = sp.factor_list(den, x)
    fac = [(q, e) for q, e in fn] + [(q, -e) for q, e in fd]
    W = sp.Integer(1)
    Tn = sp.Rational(cn) / sp.Rational(cd)
    for q, e in fac:
        W *= q ** (e // N)
        Tn *= q ** (e % N)
    Tn = sp.expand(Tn)
    if not all(e % N in (0, 1) for _, e in fac):
        raise Refuse("T not squarefree after normalization")
    return Tn, [sp.cancel(a[k] * W ** k) for k in range(N)], W


# --- the front end ---------------------------------------------------------------------------

def translate(f):
    """dict(n, T, a, W, info) for an integrand f of x, or Refuse."""
    info = classify(f)
    if info["N"] < 3:
        raise Refuse(f"n = {info['N']} (stages 2a/2b)")
    if info["genus"] < 1:
        raise Refuse("genus 0 (G0-Q)")
    for B in info["radicands"]:
        if sp.degree(sp.fraction(sp.cancel(B))[1], x) > 0:
            raise Refuse("radicand with a denominator (decision 2)")
    a = reduce_f(f, info)
    T, a, W = normalize(info["N"], info["T"], a)
    if sp.degree(T, x) < 2:
        raise Refuse("deg T < 2 after normalization")
    return dict(n=info["N"], T=T, a=a, W=W, info=info)


def source_value(tr, x0, y0):
    """The emitted source sum_k a_k(x0) y0^k."""
    return sum(complex(sp.N(tr["a"][k].subs(x, x0), 30)) * y0 ** k for k in range(tr["n"]))


def crosscheck(f, tr, tries=60, need=4):
    """Rule 3: the source (y the real n-th root of T) equals f numerically at `need`
    sample points where every radicand of f and T are positive. Returns the number of points
    compared; raises Refuse on a mismatch or too few points."""
    rng = random.Random(19)
    ok = 0
    for _ in range(tries):
        x0 = sp.Rational(rng.randint(-400, 400), rng.randint(7, 97))
        try:
            if any(sp.N(B.subs(x, x0)) <= 0 for B in tr["info"]["radicands"]):
                continue
            T0 = sp.N(tr["T"].subs(x, x0), 40)
            if T0 == 0 or (T0 < 0 and tr["n"] % 2 == 0):
                continue
            W0 = sp.N(tr["W"].subs(x, x0), 40)
            if W0 <= 0:
                continue
            # the real n-th root (the triage's convention: rational constants' odd roots are real)
            y0 = complex((1 if T0 > 0 else -1) * abs(T0) ** sp.Rational(1, tr["n"]))
            fv = complex(sp.N(f.subs(x, x0), 30))
            sv = source_value(tr, x0, y0)
        except (ZeroDivisionError, TypeError, ValueError):
            continue
        if not (abs(fv - sv) <= 1e-12 * max(1.0, abs(fv))):
            raise Refuse(f"rule-3 cross-check failed at x = {x0}: {fv} vs {sv}")
        ok += 1
        if ok >= need:
            return ok
    # no real sample points (e.g. a radicand negative on the real line, even n): complex points,
    # every root principal; with y^n = T the radicand itself (W = 1), the principal branch
    # commutes with the integer powers the source uses. A mismatch still refuses.
    if tr["W"] == 1:
        for _ in range(tries):
            x0 = sp.Rational(rng.randint(-400, 400), rng.randint(7, 97)) + \
                sp.I * sp.Rational(rng.randint(1, 400), rng.randint(7, 97))
            try:
                T0 = complex(sp.N(tr["T"].subs(x, x0), 40))
                if T0 == 0:
                    continue
                y0 = T0 ** (1.0 / tr["n"])
                fv = complex(sp.N(f.subs(x, x0), 30))
                sv = source_value(tr, x0, y0)
            except (ZeroDivisionError, TypeError, ValueError):
                continue
            if not (abs(fv - sv) <= 1e-10 * max(1.0, abs(fv))):
                raise Refuse(f"rule-3 cross-check failed at x = {x0}: {fv} vs {sv}")
            ok += 1
            if ok >= need:
                return ok
    raise Refuse(f"rule-3 cross-check: only {ok} sample points")


# --- the producer ----------------------------------------------------------------------------

def bezout(T):
    """(s, t) with s T + t T' = 1 (T squarefree)."""
    s, t, g = sp.gcdex(sp.Poly(T, x), sp.Poly(sp.diff(T, x), x))
    if g.degree() != 0:
        raise Refuse("T not squarefree")
    c = g.LC()
    return sp.expand(s.as_expr() / c), sp.expand(t.as_expr() / c)


def hermite(a, T, n, k):
    """h with (a - h' - (k/n) T'/T h) T a polynomial; None if none exists."""
    num, den = sp.fraction(sp.cancel(a))
    E = sp.expand(den)
    if sp.degree(E, x) <= 0:
        return sp.Integer(0)
    deg_n = int(max(sp.degree(num, x), 0) + sp.degree(den, x) + sp.degree(T, x) + 2)
    cs = sp.symbols(f"n0:{deg_n + 1}")
    h = sum(ci * x ** i for i, ci in enumerate(cs)) / E
    r = sp.together((a - sp.diff(h, x) - sp.Rational(k, n) * sp.diff(T, x) / T * h) * T)
    Nn, D = sp.fraction(r)
    rem = sp.Poly(sp.rem(sp.expand(Nn), sp.expand(D), x), x)
    sol = sp.solve(rem.coeffs(), cs, dict=True)
    if not sol:
        return None
    s = {ci: sol[0].get(ci, 0) for ci in cs}
    return sp.cancel(h.subs(s).subs({ci: 0 for ci in cs}))


def crK(a, h, T, n, k):
    """c_k = (a - h' - (k/n) h T'/T) T, as the run computes it."""
    return sp.cancel((a - sp.diff(h, x) - sp.Rational(k, n) * h * sp.diff(T, x) / T) * T)


def coeffs(p):
    """The coefficient list of a polynomial in x, index i = coefficient of x^i."""
    q = sp.Poly(sp.expand(p), x)
    d = q.degree()
    if d < 0:
        return []
    return [q.coeff_monomial(x ** i) for i in range(d + 1)]


def lin(c, T, n, k):
    """('sol', b) or ('incons', lam) for n T b' + k T' b = n c, deg b <= deg c + 1 - deg T."""
    d = int(sp.degree(T, x))
    rhs = sp.expand(n * c)
    if c == 0:
        return "sol", sp.Integer(0)
    M = int(sp.degree(c, x)) + 1 - d
    cols = [sp.expand(n * T * sp.diff(x ** j, x) + k * sp.diff(T, x) * x ** j) for j in range(M + 1)]
    if M >= 0:
        bs = sp.symbols(f"b0:{M + 1}")
        b = sum(bi * x ** i for i, bi in enumerate(bs))
        eq = sp.Poly(sp.expand(n * T * sp.diff(b, x) + k * sp.diff(T, x) * b - rhs), x)
        sol = sp.solve(eq.coeffs(), bs, dict=True)
        if sol:
            return "sol", sp.expand(b.subs(sol[0]).subs({bi: 0 for bi in bs}))
    rows = max([len(coeffs(p)) for p in cols + [rhs]] + [1])
    pad = lambda v: list(v) + [0] * (rows - len(v))  # noqa: E731
    rv = sp.Matrix(pad(coeffs(rhs)))
    if cols:
        A = sp.Matrix([pad(coeffs(p)) for p in cols]).T          # rows x (M + 1)
        null = A.T.nullspace()                                    # lam with lam^T A = 0
    else:
        null = [sp.eye(rows)[:, i] for i in range(rows)]
    for v in null:
        if (v.T * rv)[0] != 0:
            lam = [sp.Rational(z) for z in v]
            while lam and lam[-1] == 0:
                lam.pop()
            return "incons", lam
    raise Refuse("producer: no solution and no inconsistency vector")


def certify(tr):
    """dict(s, t, comps: k -> (h, ('sol', b) | ('incons', lam)), expected) for a translation."""
    n, T, a = tr["n"], tr["T"], tr["a"]
    s, t = bezout(T)
    d = int(sp.degree(T, x))
    comps, verdicts = {}, []
    for k in range(1, n):
        if a[k] == 0:
            verdicts.append((k, "integral"))
            continue
        h = hermite(a[k], T, n, k)
        if h is None:
            raise Refuse(f"no Hermite part in component {k} (a nonzero finite residue)")
        c = crK(a[k], h, T, n, k)
        if sp.fraction(c)[1].free_symbols:
            raise Refuse(f"remainder not a polynomial in component {k}")
        kind, w = lin(c, T, n, k)
        if kind == "sol":
            v = sp.cancel(h + w)
            chk = sp.cancel(sp.diff(v, x) + sp.Rational(k, n) * sp.diff(T, x) / T * v - a[k])
            if chk != 0:
                raise Refuse("producer bug: the component does not differentiate back")
            verdicts.append((k, "integral"))
        else:
            verdicts.append((k, "refuted" if (k * d) % n != 0 else "residueAtInfinity"))
        comps[k] = (h, (kind, w))
    ref = [k for k, v in verdicts if v == "refuted"]
    if ref:
        expected = f"notElementary {ref[0]}"
    elif all(v == "integral" for _, v in verdicts):
        expected = "integral"
    else:
        expected = "refused Risch.Super.SupRefuse.residueAtInfinity"
    return dict(s=s, t=t, comps=comps, expected=expected)


# --- Lean emission ---------------------------------------------------------------------------

def lean_q(r):
    r = sp.Rational(r)
    return f"({r.p} : ℚ)" if r.q == 1 else f"({r.p}/{r.q} : ℚ)"


def lean_poly_lvl(p):
    cs = coeffs(p)
    terms = [f"({sp.Rational(c).p}{'' if sp.Rational(c).q == 1 else '/' + str(sp.Rational(c).q)}"
             f" : Lvl 0)" + (f" * X ^ {i}" if i else "") for i, c in reversed(list(enumerate(cs))) if c != 0]
    return "(" + " + ".join(terms) + ")" if terms else "(0 : Lvl 0)"


def lean_lvl(e):
    """A rational function of x as a `Lvl 0` term."""
    num, den = sp.fraction(sp.cancel(e))
    if sp.degree(den, x) <= 0:
        return lean_poly_lvl(sp.expand(num / den))
    return f"({lean_poly_lvl(num)} / {lean_poly_lvl(den)})"


def lean_poly_xy(p):
    """A polynomial in x as an `XYExpr`."""
    cs = coeffs(p)
    terms = []
    for i, c in enumerate(cs):
        if c == 0:
            continue
        t = f".rat {lean_q(c)}" if i == 0 else (
            f".pow .x {i}" if c == 1 else f".mul (.rat {lean_q(c)}) (.pow .x {i})")
        terms.append(t)
    if not terms:
        return ".rat (0 : ℚ)"
    out = terms[0]
    for t in terms[1:]:
        out = f".add ({out}) ({t})"
    return out


def lean_src(tr):
    """The source sum_k (P_k/Q_k) y^k as an `XYExpr`."""
    terms = []
    for k in range(tr["n"]):
        if tr["a"][k] == 0:
            continue
        num, den = sp.fraction(sp.cancel(tr["a"][k]))
        lc = sp.Poly(den, x).LC()
        num, den = sp.expand(num / lc), sp.expand(den / lc)
        t = f"({lean_poly_xy(num)})"
        if sp.degree(den, x) > 0:
            t = f".mul {t} (.inv ({lean_poly_xy(den)}))"
        if k > 0:
            t = f".mul ({t}) ({'.y' if k == 1 else f'.pow .y {k}'})"
        terms.append(t)
    if not terms:
        return ".rat (0 : ℚ)"
    out = terms[0]
    for t in terms[1:]:
        out = f".add ({out}) ({t})"
    return out


def lean_cert(cert, n):
    ws = []
    for k in range(1, n):
        if k not in cert["comps"]:
            ws.append("⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩")
            continue
        h, (kind, w) = cert["comps"][k]
        lw = f".sol {lean_lvl(w)}" if kind == "sol" else \
            ".incons [" + ", ".join(lean_q(z) for z in w) + "]"
        ws.append(f"⟨{lean_lvl(h)}, {lw}⟩")
    return f"⟨{lean_lvl(cert['s'])}, {lean_lvl(cert['t'])}, [{', '.join(ws)}]⟩"


def lean_guard(tr, cert):
    return (f"#guard srun {tr['n']} {lean_poly_lvl(tr['T'])} ({lean_src(tr)})\n"
            f"    {lean_cert(cert, tr['n'])} == \"{cert['expected']}\"")
