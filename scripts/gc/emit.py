"""ADR 0025 draft (untrusted producer): Lean literals for Appendix B's tests.

Curves, order bases and maximality certificates (from spike/general-curves/maxcert.py's Round-2
producer), irreducibility certificates (search over a, q; Rabin's Bezout witnesses over GF(q)),
and place witnesses for chosen fibres (`places.py`).

Usage: ~/venvs/risch/bin/python -I scripts/gc/emit.py > Data.lean
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import maxcert as M  # noqa: E402
import sympy as sp  # noqa: E402

x, y = M.x, sp.Symbol("y")
A, K = M.A, M.K


def lq(r):
    r = sp.Rational(r)
    return f"({r.p}/{r.q} : ℚ)" if r.q != 1 else f"({r.p} : ℚ)"


def lpoly(e, var=x):
    """Lean `ofList [...]` for a polynomial (sympy expr or A element)."""
    if isinstance(e, (int, Fraction)):
        e = sp.Rational(e)
    elif not isinstance(e, sp.Basic):
        e = A.to_sympy(e)
    P = sp.Poly(sp.expand(e), var)
    if P.is_zero:
        return "(0 : PQ)"
    cs = P.all_coeffs()[::-1]
    return "ofList [" + ", ".join(lq(c) for c in cs) + "]"


def llist(xs):
    return "[" + ", ".join(xs) + "]"


def curve_lean(C):
    low = [lpoly(K.to_sympy(C.a[i])) for i in range(C.n)]
    return f"⟨{C.n}, {llist(low)}⟩"


def irr_cert(g, var, n):
    """(a-free) certificate for monic g in Q[var] of degree n: q and Rabin witnesses."""
    for q in sp.primerange(3, 400):
        P = sp.Poly(g, var)
        if any(sp.Rational(c).q % q == 0 for c in P.all_coeffs()):
            continue
        Pq = sp.Poly(g, var, modulus=q)
        if Pq.degree() != n or not Pq.is_irreducible:
            continue
        wit = []
        rs = sorted(set(sp.primefactors(n)))
        X = sp.Poly(var, var, modulus=q)
        for r in rs:
            h = sp.Poly(sp.rem((X ** (q ** (n // r))).as_expr(), Pq.as_expr(), var, modulus=q), var,
                        modulus=q) - X
            h = sp.Poly(sp.rem(h.as_expr(), Pq.as_expr(), var, modulus=q), var, modulus=q)
            s, t, gg = sp.gcdex(h, Pq)
            assert gg.as_expr() == 1, gg
            wit.append(([int(c) % q for c in sp.Poly(s.as_expr(), var).all_coeffs()[::-1]],
                        [int(c) % q for c in sp.Poly(t.as_expr(), var).all_coeffs()[::-1]]))
        return q, wit
    raise RuntimeError("no q")


def irr_lean(q, wit):
    pairs = ", ".join(f"({llist(map(str, s))}, {llist(map(str, t))})" for s, t in wit)
    return f"⟨{q}, [{pairs}]⟩"


def curve_irr(fexpr, n):
    for a in list(range(0, 12)) + list(range(-1, -12, -1)):
        g = sp.expand(fexpr.subs(x, a))
        if sp.Poly(g, y).degree() != n:
            continue
        if not sp.Poly(g, y).is_irreducible:
            continue
        try:
            q, wit = irr_cert(g, y, n)
            return a, q, wit
        except RuntimeError:
            continue
    raise RuntimeError("no specialization")


def basis_lean(C, B):
    n = C.n
    nums, dens = [], []
    for j in range(n):
        col = [K.to_sympy(B[i][j]) for i in range(n)]
        den = sp.lcm([sp.fraction(sp.cancel(c))[1] for c in col])
        den = sp.Poly(den, x).monic().as_expr()
        nums.append(llist([lpoly(sp.cancel(c * den)) for c in col]))
        dens.append(lpoly(den))
    return f"⟨{llist(nums)}, {llist(dens)}⟩"


def mat_lean(Mx):
    return llist([llist([lpoly(e) for e in row]) for row in Mx])


def maxcert_lean(C, B, cert):
    n = C.n
    one = llist([lpoly(e) for e in cert["one"]])
    m = llist([llist([llist([lpoly(e) for e in cert["m"][i, j]]) for j in range(n)]) for i in range(n)])
    p = cert["p"]
    disc = sp.Poly(A.to_sympy(sp.polys.matrices.DomainMatrix(cert["T"], (n, n), A).det()), x)
    pe = sp.Poly(A.to_sympy(p), x) ** cert["e"]
    a2, r = sp.div(pe, disc)
    assert r.is_zero
    D = cert["D"]
    d = [D[i][i] for i in range(n)]
    g = cert["gs"]
    h = [M.adiv(p, gi)[0] for gi in g]
    de = [M.adiv(d[i], g[i])[0] if d[i] != A.zero else A.zero for i in range(n)]
    al = [ab[0] for ab in cert["albe"]]
    be = [ab[1] for ab in cert["albe"]]
    Cw = llist([llist([llist([lpoly(e) for e in cert["Cw"][j, mm]]) for mm in range(n)]) for j in range(n)])
    fields = [one, m, lpoly(p), str(cert["e"]), lpoly(disc.as_expr()), lpoly(a2.as_expr()), lpoly(1),
              lpoly(1), lpoly(0), lpoly(cert["s"]), lpoly(cert["t"]), mat_lean(cert["U"]),
              mat_lean(cert["V"]), mat_lean(cert["Vi"]), llist([lpoly(e) for e in d]),
              llist([lpoly(e) for e in g]), llist([lpoly(e) for e in h]),
              llist([lpoly(e) for e in al]), llist([lpoly(e) for e in be]), str(cert["k"]), Cw,
              mat_lean(cert["Psi"]), mat_lean(cert["R"])]
    # ADR 0065 D-C1-1: (c4′) chain witnesses are filled in Lean by the untrusted `MaxCert.withChain`
    return "MaxCert.withChain { " + ", ".join(f"{k} := {v}" for k, v in zip(
        ["one", "m", "p", "e", "a", "a₂", "w", "al'", "be'", "s", "t", "U", "V", "Vi", "d", "g", "h",
         "al", "be", "k", "Cw", "Psi", "R"], fields)) + f" }} {n}"


def emit_curve(tag, fexpr_str):
    C = M.Curve(sp.sympify(fexpr_str, locals={"x": x}), tag)
    B, data, _ = M.integral_basis(C)
    cert = M.certificate(C, B, data)
    assert not M.check(C, cert)
    fexpr = sp.sympify(fexpr_str, locals={"x": x, "y": y})
    a, q, wit = curve_irr(fexpr, C.n)
    out = [f"def C_{tag} : Curve := {curve_lean(C)}",
           f"def B_{tag} : OrderBasis := {basis_lean(C, B)}",
           f"def MC_{tag} : MaxCert := {maxcert_lean(C, B, cert)}",
           f"def IA_{tag} : ℚ := {lq(a)}",
           f"def IC_{tag} : IrrCert := {irr_lean(q, wit)}"]
    return "\n".join(out), (C, B, data, cert)


CURVES = {
    "cusp": "y**2 - x**3",
    "tri": "y**3 - x**4*(x - 1)**2*(x + 1)*(x + 2)*(x + 3)",
    "quart": "y**4 + x**4 - 1",
    "cuspInf": "y**2 - x",
    "cub": "y**3 - y - x",
}

if __name__ == "__main__" and "--neg" not in sys.argv and "--six" not in sys.argv:
    print("-- Generated by scripts/gc/emit.py; untrusted data for the checkers.\n")
    for tag, f in CURVES.items():
        s, _ = emit_curve(tag, f)
        print(s + "\n")


def emit_negatives():
    """The cusp's equation order: its honest best-effort certificate, and the g_i = 1 forgery."""
    C = M.Curve(sp.sympify("y**2 - x**3", locals={"x": x}), "eq")
    Beq = M.ident(C.n, K)
    _, deq = M.round2_step(C, Beq)
    ceq = M.certificate(C, Beq, deq)
    assert M.check(C, ceq)
    cf = M.forge_g_one(C, Beq, deq)
    assert M.check(C, cf)
    M.WEAK_C3 = True
    assert not M.check(C, cf), "the forgery must pass the weakened mirror"
    M.WEAK_C3 = False
    return "\n".join([f"def Beq_cusp : OrderBasis := {basis_lean(C, Beq)}",
                      f"def MCeq_cusp : MaxCert := {maxcert_lean(C, Beq, ceq)}",
                      f"def MCforge_cusp : MaxCert := {maxcert_lean(C, Beq, cf)}"])


def emit_six():
    """v2 (review M-1): an irreducibility certificate with n = 6 (two prime factors, 2 and 3)."""
    fexpr = sp.sympify("y**6 + x*y + 1", locals={"x": x, "y": y})
    a, q, wit = curve_irr(fexpr, 6)
    C = M.Curve(fexpr.subs(y, sp.Symbol("y")), "six")
    return f"def C_six : Curve := {curve_lean(C)}\ndef IA_six : ℚ := {lq(a)}\ndef IC_six : IrrCert := {irr_lean(q, wit)}"


if __name__ == "__main__" and "--six" in sys.argv:
    print(emit_six())

if __name__ == "__main__" and "--neg" in sys.argv:
    print(emit_negatives())
