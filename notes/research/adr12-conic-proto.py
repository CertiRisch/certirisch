"""ADR 0012 prototype (untrusted, research only): the 152 F2 conics over a quadratic field.

For each entry refused by G0-Q with "conic: no rational point found"
(corpus/g0q_rubialg_results.json), try the quadratic fields that give a point on z^2 = r(x)
(r = alpha x^2 + beta x + gamma, the radicand's squarefree part):
  * K = Q(sqrt(alpha)): the point at infinity, t = z - sqrt(alpha) x (as `_param2`);
  * K = Q(sqrt(r(x0))) for small rational x0 (x0 = 0 first): the point (x0, sqrt(r(x0))).
Transport the integrand to K(t) (g = f(X, Y) * X'(t)), take its log part A/D after Hermite
reduction, and check that every residue A(b)/D'(b) lies in K: for each irreducible factor p of D
over K, A * (D')^-1 mod p must be a constant. Report, per entry, the first K (in that order) with
all residues in K, or that none of the candidates has them. Arithmetic in K is exact: a symbol w
with w^2 = d, reduced, then SymPy's QQ<sqrt(d)>. A research measurement for ADR 0012's corpus
impact; nothing here is trusted or used by Lean.

Usage: python -I adr12-conic-proto.py corpus/g0q_rubialg_results.json
"""
import json
import sys
from collections import Counter

import sympy as sp
from sympy.integrals.rationaltools import ratint_ratpart

x, t, z = sp.symbols("x t z")


def sqfree_int(q):
    q = sp.Rational(q)
    n = q.p * q.q
    s = -1 if n < 0 else 1
    m = 1
    for p, e in sp.factorint(abs(n)).items():
        if e % 2:
            m *= p
    return s * m


def radicand(f):
    pw = [p for p in f.atoms(sp.Pow) if p.exp.is_Rational and p.exp.q == 2 and p.base.has(x)]
    bases = {p.base for p in pw}
    assert len(bases) == 1, bases
    return bases.pop()


def candidates(r, poles=()):
    """The point at infinity, small rational x0, then the integrand's rational poles (review
    M-1: a rational pole x0 gives a point over Q(sqrt(r(x0))), where its residues live)."""
    R = sp.Poly(r, x)
    al, be, ga = [sp.Rational(c) for c in R.all_coeffs()]
    out = [("inf", sqfree_int(al), None)]
    seen = {sqfree_int(al)}
    small = [0, 1, -1, 2, -2, sp.Rational(1, 2), sp.Rational(-1, 2), 3, -3]
    for x0 in small + sorted(set(poles) - set(small)):
        v = R.eval(x0)
        if v == 0:
            continue
        d = sqfree_int(v)
        if d not in seen:
            seen.add(d)
            out.append(("pt", d, sp.Rational(x0)))
    return al, be, ga, out


w = sp.Symbol("w")  # w^2 = d: exact arithmetic in Q(sqrt(d)) without SymPy's radical forms


def param(r, al, be, ga, kind, d, x0):
    """X(t), Z(t) with Z^2 = r(X), with coefficients in Q[w], w^2 = d."""
    if kind == "inf":
        k = sp.sqrt(sp.Rational(al) / d)  # al = k^2 d, k rational
        assert k.is_Rational, (al, d)
        s0 = k * w
        X = (ga - t**2) / (2 * s0 * t - be)
        Z = t + s0 * X
    else:
        v = sp.Poly(r, x).eval(x0)
        k = sp.sqrt(sp.Rational(v) / d)
        assert k.is_Rational, (v, d)
        z0 = k * w
        dr = sp.diff(r, x).subs(x, x0)
        u = (dr - 2 * z0 * t) / (t**2 - al)
        X = x0 + u
        Z = z0 + t * u
    return sp.together(X), sp.together(Z)


def reduce_w(e, d):
    """Numerator and denominator of a rational function in t over Q[w], reduced mod w^2 - d,
    as Polys in t over Q(sqrt(d))."""
    num, den = sp.fraction(sp.together(e))
    # rationalize the denominator: multiply by its conjugate (w -> -w)
    num, den = sp.expand(num * den.subs(w, -w)), sp.expand(den * den.subs(w, -w))
    red = lambda q: sp.rem(sp.Poly(q, w), sp.Poly(w**2 - d, w)).as_expr()
    num, den = red(num), red(den)
    assert not sp.Poly(den, w).degree() > 0, den
    ext = sp.sqrt(d)
    K = sp.QQ.algebraic_field(ext)
    P = sp.Poly(num.subs(w, ext), t, domain=K)
    Q = sp.Poly(den.subs(w, ext), t, domain=K)
    return P, Q, K


def ext_euclid(a, b, c):
    """s, t with s*a + t*b = c and deg s < deg b (b, a coprime)."""
    s_, t_, h = a.gcdex(b)
    q, r = c.div(h)
    assert r.is_zero
    s_, t_ = s_ * q, t_ * q
    if b.degree() > 0:
        qq, s_ = s_.div(b)
        t_ = t_ + qq * a
    return s_, t_


def hermite(A, D):
    """Bronstein's HermiteReduce (p.44, Mack's linear version): A/D = g' + A*/D*, D* squarefree.
    Returns (A*, D*), Polys over K."""
    Dm = D.gcd(D.diff())
    Ds = D.quo(Dm)
    while Dm.degree() > 0:
        Dm2 = Dm.gcd(Dm.diff())
        Dms = Dm.quo(Dm2)
        B, C = ext_euclid((-Ds * Dm.diff()).quo(Dm), Dms, A)
        A = C - B.diff() * Ds.quo(Dms)
        Dm = Dm2
    return A, Ds


def residues_split(g, d):
    P, Q, K = reduce_w(g, d)
    _, P = P.div(Q)  # the polynomial part has no residues
    if P.is_zero:
        return True, 0
    A, Ds = hermite(P, Q)
    _, A = A.div(Ds)
    if A.is_zero:
        return True, 0
    # All residues lie in K iff, for every irreducible factor p of D* over K, the residue
    # polynomial A * (D*')^-1 mod p is a constant (its value at each root of p is the residue,
    # and a polynomial of degree < deg p that takes a value in K at a root of p is constant).
    _, facs = Ds.factor_list()
    ok = True
    for p_, _e in facs:
        inv, _, h = Ds.diff().gcdex(p_)
        r = (A * inv).rem(p_)
        if r.degree() > 0:
            ok = False
    return ok, Ds.degree()


def main(path):
    d = json.load(open(path))
    ref = [e for e in d if "no rational point" in str(e.get("reason", ""))]
    tally = Counter()
    rows = []
    for e in ref:
        f = sp.sympify(e["sympy"], locals={"x": x})
        a = radicand(f)
        num, den = sp.fraction(sp.together(a))
        # z^2 = r with y = s*z/q as in _param2: here only the squarefree part's field matters
        P = sp.Poly(sp.expand(num * den), x)
        c, facs = P.factor_list()
        r = sp.Integer(1)
        s = sp.Integer(1)
        for fac, k in facs:
            s *= fac.as_expr() ** (k // 2)
            r *= fac.as_expr() ** (k % 2)
        sgn = 1 if c > 0 else -1
        cc = sp.Rational(c)
        r = sp.expand(r * sgn * sqfree_int(abs(cc)))
        scale = sp.sqrt(abs(cc) / sqfree_int(abs(cc)))  # rational: |c| = scale^2 * sqfree(|c|)
        if sp.Poly(r, x).degree() != 2:
            tally["not degree 2"] += 1
            continue
        fr = f.replace(lambda u: u.is_Pow and u.base == a and u.exp.is_Rational and u.exp.q == 2,
                       lambda u: sp.Integer(1))
        fden = sp.fraction(sp.together(fr))[1]
        poles = sp.roots(sp.Poly(fden, x), filter="Q").keys() if fden.has(x) else []
        al, be, ga, cands = candidates(r, [sp.Rational(p) for p in poles])
        found = None
        tried = []
        for kind, dd, x0 in cands:
            X, Z = param(r, al, be, ga, kind, dd, x0)
            # y = sqrt(a) = scale * s * z / den  (principal branch up to sign; residues' field only)
            Y = sp.together(scale * s.subs(x, X) * Z / den.subs(x, X))
            fy = f.replace(lambda w: w.is_Pow and w.base == a and w.exp.is_Rational and w.exp.q == 2,
                           lambda w: Y ** int(2 * w.exp))
            g = sp.together(fy.subs(x, X) * sp.diff(X, t))
            assert not g.has(x) and not g.has(sp.sqrt(a)), g
            try:
                ok, deg = residues_split(g, dd)
            except Exception as ex:  # record and go on
                ok, deg = False, f"error: {type(ex).__name__}"
                if "--debug" in sys.argv:
                    print("DEBUG", e["sympy"], kind, dd, g)
            tried.append((kind, dd, ok, deg))
            if ok:
                found = (kind, dd)
                break
        key = f"split over Q(sqrt({found[1]})) via {found[0]}" if found else "no candidate K splits"
        tally[key] += 1
        rows.append((e["file"], e["line"], e["sympy"], tried))
    for k, v in sorted(tally.items(), key=lambda kv: -kv[1]):
        print(f"{v:4d}  {k}")
    for r in rows:
        if not any(ok for _, _, ok, _ in r[3]):
            print("NO SPLIT:", r[0], r[1], r[2], r[3])


if __name__ == "__main__":
    main(sys.argv[1])
