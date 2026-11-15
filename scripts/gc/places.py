"""ADR 0025 draft (untrusted producer): place and fibre witnesses for Appendix B.

For a curve f(x, y), a residue field Q(theta) = Q[z]/(mu), x = alpha + c t^e and a truncated
y-expansion, compute M, the simple root z0 of h(Z) = [t^M] f(x(t), Y_N + t^N Z), and dinv.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp  # noqa: E402
from emit import lpoly, llist, irr_cert, irr_lean, x, y  # noqa: E402

t, z, Z = sp.symbols("t z Z")


def red(e, mu):
    """reduce a polynomial in z (rational coefficients) mod mu"""
    e = sp.expand(e)
    return sp.rem(e, mu, z) if sp.degree(mu, z) > 0 else e


def place(f, mu, alpha, e, c, ys, unif, resgen, tag, pi=None):
    N = len(ys)
    xt = alpha + c * t ** e
    Y = sum(ys[i] * t ** i for i in range(N)) + t ** N * Z
    G = sp.expand(f.subs({x: xt, y: Y}))
    P = sp.Poly(G, t, Z)
    coeffs = {}
    for (i, j), cf in P.terms():
        r = red(cf, mu)
        if r != 0:
            coeffs[(i, j)] = r
    M = min(i for (i, j) in coeffs)
    hZ = [coeffs.get((M, j), 0) for j in range(max(j for (i, j) in coeffs) + 1)]
    deg = max(j for j in range(len(hZ)) if hZ[j] != 0)
    assert deg == 1, f"{tag}: h(Z) of degree {deg}; extend the witness"
    a1, a0 = hZ[1], hZ[0]
    a1inv = sp.invert(a1, mu, z) if sp.degree(mu, z) > 0 else 1 / a1
    z0 = red(-a0 * a1inv, mu)
    dinv = red(a1inv, mu)
    q, wit = irr_cert(mu, z, sp.degree(mu, z)) if sp.degree(mu, z) > 1 else (2, [])
    zp = lambda e_: lpoly(sp.expand(e_), z)  # noqa: E731
    fields = [zp(mu), irr_lean(q, wit), zp(alpha), str(e), zp(c), zp(red(1 / c if sp.degree(mu, z) == 0 else
                                                                        sp.invert(c, mu, z), mu)),
              llist([zp(red(v, mu)) for v in ys]), str(M), zp(z0), zp(dinv),
              llist([lpoly(u) for u in unif]), llist([lpoly(u) for u in resgen])]
    if pi is not None and sp.degree(pi, x) > 1:
        pq, pwit = irr_cert(pi, x, sp.degree(pi, x))
        pirr = irr_lean(pq, pwit)
    else:
        pirr = "⟨2, []⟩"
    fields = [pirr] + fields
    names = ["πIrr", "μ", "μIrr", "α", "e", "c", "cinv", "ys", "M", "z0", "dinv", "unif", "resgen"]
    return f"def PW_{tag} : PlaceW := {{ " + ", ".join(f"{k} := {v}" for k, v in zip(names, fields)) + " }"


def series_root(expr, var, k, N):
    """the first N coefficients of expr^(1/k) at var = 0 (expr(0) = 1)"""
    s = sp.series(expr ** sp.Rational(1, k), var, 0, N).removeO()
    return [sp.expand(s).coeff(var, i) for i in range(N)]


def main():
    out = []
    # cusp y^2 = x^3, fibre x = 0: x = t^2, y = t^3
    f = y ** 2 - x ** 3
    out.append(place(f, z, 0, 2, 1, [0, 0, 0, 1], [0, 1], [0, 0], "cusp0"))
    # cusp, fibre x = 1: two places y = +-(1 + t)^(3/2)
    r = series_root((1 + t) ** 3, t, 2, 3)
    out.append(place(f, z, 1, 1, 1, r, [x - 1, 0], [0, 0], "cusp1p"))
    out.append(place(f, z, 1, 1, 1, [-v for v in r], [x - 1, 0], [0, 0], "cusp1m"))
    # trigonal y^3 = x^4 u(x), u = (x-1)^2 (x+1)(x+2)(x+3), u(0) = 6; fibre x = 0:
    # x = t^3/6, y = (t^4/6) (u(x)/6)^(1/3)
    ftri = y ** 3 - x ** 4 * (x - 1) ** 2 * (x + 1) * (x + 2) * (x + 3)
    u = ((x - 1) ** 2 * (x + 1) * (x + 2) * (x + 3)).subs(x, t ** 3 / 6) / 6
    r = series_root(u, t, 3, 12)
    ys = [0] * 4 + [sp.Rational(1, 6) * v for v in r[:9]]
    out.append(place(ftri, z, 0, 3, sp.Rational(1, 6), ys, [0, 1, 0], [0, 0, 0], "tri0"))
    # trigonal, fibre x = 2: T(2) = 960 = 4^3 * 15; one place, residue field Q(15^(1/3))
    T = x ** 4 * (x - 1) ** 2 * (x + 1) * (x + 2) * (x + 3)
    r = series_root(sp.expand(T.subs(x, 2 + t) / 960), t, 3, 3)
    mu = z ** 3 - 15
    ys = [sp.expand(4 * z * v) for v in r]
    # resgen: y/4 = (x/4) b1 has value z at t = 0 (b1 = y/x)
    out.append(place(ftri, mu, 2, 1, 1, ys, [x - 2, 0, 0], [0, x / 4, 0], "tri2"))
    # the cusp at infinity: atInf = w^2 - t; fibre t = 0: t = s^2, w = s
    finf = y ** 2 - x
    out.append(place(finf, z, 0, 2, 1, [0, 1], [0, 1], [0, 0], "cuspInf"))
    # v2: the cusp over the irreducible pi = x^2 - 2: one place, e = 1, residue field Q(2^(1/4)),
    # alpha = z^2, y = z^3 (1 + t/z^2)^(3/2); f = deg mu / deg pi = 2
    mu4 = z ** 4 - 2
    raw = series_root((1 + t / z ** 2) ** 3, t, 2, 4)
    def redq(e_):
        n_, d_ = sp.fraction(sp.together(e_))
        return red(n_ * sp.invert(d_, mu4, z), mu4) if sp.degree(d_, z) > 0 else red(e_, mu4)
    ys = [redq(z ** 3 * v) for v in raw]
    out.append(place(f, mu4, z ** 2, 1, 1, ys, [x ** 2 - 2, 0], [0, 1], "cusp2", pi=x ** 2 - 2))
    # v2: y^3 - y - x over x = 0: three rational places y = r + ..., r in {-1, 0, 1}
    fc = y ** 3 - y - x
    for tag, r in [("cubm", -1), ("cub0", 0), ("cubp", 1)]:
        Ys = sp.Integer(r)
        for _ in range(4):
            Ys = sp.series(Ys - (Ys ** 3 - Ys - t) / (3 * Ys ** 2 - 1), t, 0, 5).removeO()
        ys = [sp.expand(Ys).coeff(t, i) for i in range(4)]
        out.append(place(fc, z, 0, 1, 1, ys, [x, 0, 0], [0, 0, 0], tag))
    print("\n\n".join(out))


if __name__ == "__main__":
    main()
