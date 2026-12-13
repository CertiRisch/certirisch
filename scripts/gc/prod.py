"""ADR 0029 draft (untrusted producer): Lean literals for Appendix B.

* local maximality certificates at p = t for the curves at infinity (S9 needs mc.p = X);
* place witnesses with long `ys` (Newton series from scripts/gc/rr.py; the rest from ADR 0025's
  places.py);
* L(D) certificates (Hess Thm 5.1 via rr.py's producer), converted to the draft's coordinates
  (v_j = delta^-1 sum_k N[k][j] b_k); the left inverses L come from a second pass (`--linv`), which
  reads the band matrices printed by the Lean checker itself (`psiFin`/`psiInf`) and inverts them.

Usage: ~/venvs/risch/bin/python -I scripts/gc/prod.py > Data.lean
       ~/venvs/risch/bin/python -I scripts/gc/prod.py --linv psi.out > Linv.lean
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rr  # noqa: E402
from rr import MC, sp, K, A, z_, Place, Fibre, Apoly  # noqa: E402
import emit as EM  # noqa: E402
import places as PL  # noqa: E402

x = MC.x
y = sp.Symbol("y")
t = sp.Symbol("t")
th = z_


def bezout_pair(pA, Dii, gi):
    """(al, be) with al*p + be*d_i = g_i (MaxCert's (c3) Smith witnesses). `gcdex` returns the monic
    gcd; the Smith data's g_i may be a non-monic associate of it (y^3 = x^4 + 2 at infinity:
    p = t, d_i = t/2 + t^5, g_i = t/2), so the pair is scaled by the unit g_i/gcd. Before this fix
    the pair was dropped (set to (0, 0)) and checkMaxAt refused the certificate (ADR 0032 draft,
    2026-11-15)."""
    if Dii == A.zero:
        return (A.one, A.zero)
    al, be, gg = A.gcdex(pA, Dii)
    if gg == gi:
        return (al, be)
    u, r = A.div(gi, gg)
    if r == A.zero and u.degree() == 0:
        return (al * u, be * u)
    return (A.zero, A.zero)


# ------------------------------------------------------------------ local MaxCert at p
def local_cert(C, B, pexpr):
    """Round 2 data with p forced; v2 fields a = p^v, w = disc / p^v."""
    orig = sp.sqf_part
    sp.sqf_part = lambda e, *a, **k: pexpr
    try:
        Bn, data = MC.round2_step(C, B)
    finally:
        sp.sqf_part = orig
    assert Bn is B, "not maximal at p"
    n = C.n
    pA = data["pA"]
    disc = A.from_sympy(data["disc"].as_expr())
    v = rr.mult_in(disc, pA)
    a = pA ** v
    w = A.div(disc, a)[0]
    alp, bep, g = A.gcdex(w, pA)
    assert g == A.one
    pp = A.from_sympy(sp.diff(A.to_sympy(pA), x))
    s, tt, g2 = A.gcdex(pA, pp)
    assert g2 == A.one
    G = data["G"]
    m = data["m"]

    def elem_mul(c1, c2):
        return [sum((K.convert(c1[i]) * K.convert(c2[j]) * m[i, j][s_] for i in range(n) for j in range(n)),
                    K.zero) for s_ in range(n)]
    import itertools
    k = 1
    while True:
        ok = True
        for tup in itertools.product(range(n), repeat=k):
            vv = [K.convert(e_) for e_ in G[tup[0]]]
            for j in tup[1:]:
                vv = elem_mul([MC.toA(e_) for e_ in vv], G[j])
            if not all(MC.is_poly(e_ / K.convert(pA)) for e_ in vv):
                ok = False
                break
        if ok:
            break
        k += 1
        assert k <= 8
    Uh = data["Uh"]
    Nphi = len(data["Phi"])
    Psi = [Uh[i][:Nphi] for i in range(n)]
    Rw = [[-Uh[i][Nphi + j] for j in range(n)] for i in range(n)]
    albe = [bezout_pair(pA, data["D"][i][i], data["gs"][i]) for i in range(n)]
    Binv = MC.kmat_inv(B)
    one = [MC.toA(Binv[i][0]) for i in range(n)]
    D = data["D"]
    d = [D[i][i] for i in range(n)]
    gs = data["gs"]
    h = [MC.adiv(pA, gi)[0] for gi in gs]
    lp = EM.lpoly
    mlean = EM.mat_lean
    Cw = EM.llist([EM.llist([EM.llist([lp(e) for e in data["Cw"][j, mm]]) for mm in range(n)]) for j in range(n)])
    mm_ = EM.llist([EM.llist([EM.llist([lp(MC.toA(e)) for e in m[i, j]]) for j in range(n)]) for i in range(n)])
    fields = [EM.llist([lp(e) for e in one]), mm_, lp(pA), str(v), lp(a), lp(1), lp(w), lp(alp), lp(bep),
              lp(s), lp(tt), mlean(data["U"]), mlean(data["V"]), mlean(data["Vi"]),
              EM.llist([lp(e) for e in d]), EM.llist([lp(e) for e in gs]), EM.llist([lp(e) for e in h]),
              EM.llist([lp(ab[0]) for ab in albe]), EM.llist([lp(ab[1]) for ab in albe]), str(k), Cw,
              mlean(Psi), mlean(Rw)]
    names = ["one", "m", "p", "e", "a", "a₂", "w", "al'", "be'", "s", "t", "U", "V", "Vi", "d", "g", "h",
             "al", "be", "k", "Cw", "Psi", "R"]
    # ADR 0065 D-C1-1: (c4′) chain witnesses are filled in Lean by the untrusted `MaxCert.withChain`
    return "MaxCert.withChain { " + ", ".join(f"{k_} := {v_}" for k_, v_ in zip(names, fields)) + f" }} {n}"


def local_basis(C, pexpr):
    """the p-maximal order (Round 2 with p forced), from the equation order"""
    orig = sp.sqf_part
    sp.sqf_part = lambda e, *a, **k: pexpr
    try:
        B = MC.ident(C.n, K)
        for _ in range(12):
            Bn, _ = MC.round2_step(C, B)
            if Bn is B:
                return B
            B = Bn
    finally:
        sp.sqf_part = orig
    raise RuntimeError("no convergence")


# ------------------------------------------------------------------ place witnesses
def ys_of(P, N):
    return [P.F.to_expr(P.ys.coeff(k)) for k in range(N)]


def placeW(f, P, N, unif, resgen, tag, pi=None):
    """G2 PlaceW text for the rr place P (finite, x = alpha + c s^e), ys of length N."""
    mu = P.F.mu_expr
    alpha = P.F.to_expr(P.alpha)
    c = P.F.to_expr(P.c)
    return PL.place(f, mu, alpha, P.e, c, ys_of(P, N), unif, resgen, tag, pi=pi)


# ------------------------------------------------------------------ L certificates
def lcert_lean(C, B, fibs, finf, D, cert, name):
    """the LCert literal without L (placeholders), and the meta for pass 2"""
    lp = EM.lpoly
    N = cert["N"]
    n = C.n
    Nl = EM.llist([EM.llist([lp(N[k][j]) for j in range(n)]) for k in range(n)])
    Sl = EM.llist([EM.llist([lp(cert["S"][k][j]) for j in range(n)]) for k in range(n)])
    d = EM.llist([f"({v} : ℤ)" for v in cert["d"]])
    ex = lambda l: EM.llist([str(v) for v in l])  # noqa: E731
    Ls = EM.llist(["[]" for _ in fibs])
    return (f"def LC_{name} : LCert := {{ N := {Nl}, d := {d}, S := {Sl}, dexp := {ex(cert['dexp'])}, "
            f"hexp := {ex(cert['hexp'])}, gexp := {ex(cert['gexp'])}, L := {Ls}, Linf := [] }}")


def mults_lean(fibs, finf, D, name):
    fin = EM.llist([EM.llist([f"({D.get(P.name, 0)} : ℤ)" for P in f.places]) for f in fibs])
    inf = EM.llist([f"({D.get(P.name, 0)} : ℤ)" for P in finf.places])
    return f"def M_{name} : Mults := ⟨{fin}, {inf}⟩"


# ------------------------------------------------------------------ the curves
EXTRA = {}
INFSEP = {}


def curve_data(name):
    """(C, B, Cinf, Binf, finite fibres [(key, pi, [(rr place, G2 place on C, unif, resgen)], sep)],
    infinite [(rr place in F coords, rr place on Cinf, unif, resgen)], genus)"""
    if name == "cusp":
        f = sp.sympify("y**2 - x**3", locals={"x": x})
        finf = sp.sympify("y**2 - x", locals={"x": x})
        C = MC.Curve(f, "cusp"); Ci = MC.Curve(finf, "cuspInf")
        fins = [
            ("x", x, [(Place(C, th, 0, 2, 1, 3, 1, name="c0"), [0, 1], [0, 0])], []),
            ("x - 1", x - 1, [(Place(C, th, 1, 1, 1, 0, 1, name="c1p"), [x - 1, 0], [0, 0]),
                              (Place(C, th, 1, 1, 1, 0, -1, name="c1m"), [x - 1, 0], [0, 0])],
             [[-1, x]]),
            ("x**2 - 2", x ** 2 - 2, [(Place(C, th ** 4 - 2, th ** 2, 1, 1, 0, th ** 3, name="c2"),
                                       [x ** 2 - 2, 0], [0, 1])], []),
        ]
        infs = [(Place(C, th, 0, 2, 1, -3, 1, infinite=True, name="cinf"),
                 Place(Ci, th, 0, 2, 1, 1, 1, name="cinf'"), [0, 1], [0, 0])]
        # a forgery's ingredient: the fibre of C.atInf over t - 1 (finite places of FF C)
        EXTRA["cusp"] = ("x - 1", x - 1, [(Place(Ci, th, 1, 1, 1, 0, 1, name="ct1p"), [x - 1, 0], [0, 0]),
                                          (Place(Ci, th, 1, 1, 1, 0, -1, name="ct1m"), [x - 1, 0], [0, 0])],
                         [[-1, 1]])
        return f, finf, C, Ci, fins, infs, 0
    if name == "pic":
        f = sp.sympify("y**3 - x**4 - 1", locals={"x": x})
        finf = sp.sympify("y**3 - x**2 - x**6", locals={"x": x})
        C = MC.Curve(f, "pic"); Ci = MC.Curve(finf, "picInf")
        fins = [
            ("x", x, [(Place(C, th, 0, 1, 1, 0, 1, name="p01"), [x, 0, 0], [0, 0, 0]),
                      (Place(C, th ** 2 + th + 1, 0, 1, 1, 0, th, name="p0w"), [x, 0, 0], [0, 1, 0])],
             [[-1, 1, 0]]),
            ("x - 1", x - 1, [(Place(C, th ** 3 - 2, 1, 1, 1, 0, th, name="p1"), [x - 1, 0, 0],
                               [0, 1, 0])], []),
        ]
        infs = [(Place(C, th, 0, 3, 1, -4, 1, infinite=True, name="pinf"),
                 Place(Ci, th, 0, 3, 1, 2, 1, name="pinf'"), "UNIF", [0, 0, 0])]
        return f, finf, C, Ci, fins, infs, 3
    if name == "six":   # y² = x⁶ + 1, genus 2: two rational places at infinity; C.atInf = C (review L-2, M-3)
        f = sp.sympify("y**2 - x**6 - 1", locals={"x": x})
        finf = sp.sympify("y**2 - x**6 - 1", locals={"x": x})
        C = MC.Curve(f, "six"); Ci = MC.Curve(finf, "sixInf")
        fins = [
            ("x", x, [(Place(C, th, 0, 1, 1, 0, 1, name="s01"), [x, 0], [0, 0]),
                      (Place(C, th, 0, 1, 1, 0, -1, name="s0m"), [x, 0], [0, 0])], [[-1, 1]]),
        ]
        infs = [(Place(C, th, 0, 1, 1, -3, 1, infinite=True, name="sinfp"),
                 Place(Ci, th, 0, 1, 1, 0, 1, name="sinfp'"), [x, 0], [0, 0]),
                (Place(C, th, 0, 1, 1, -3, -1, infinite=True, name="sinfm"),
                 Place(Ci, th, 0, 1, 1, 0, -1, name="sinfm'"), [x, 0], [0, 0])]
        INFSEP["six"] = [[-1, 1]]
        return f, finf, C, Ci, fins, infs, 2
    if name == "ell":   # y² = x³ + x, genus 1: a ramified rational place at x = 0 with a non-terminating
        # expansion y = s (1 + s⁴)^{1/2} (review L-2)
        f = sp.sympify("y**2 - x**3 - x", locals={"x": x})
        finf = sp.sympify("y**2 - x - x**3", locals={"x": x})
        C = MC.Curve(f, "ell"); Ci = MC.Curve(finf, "ellInf")
        fins = [
            ("x", x, [(Place(C, th, 0, 2, 1, 1, 1, name="e0"), [0, 1], [0, 0])], []),
            ("x - 1", x - 1, [(Place(C, th ** 2 - 2, 1, 1, 1, 0, th, name="e1"), [x - 1, 0], [0, 1])], []),
        ]
        infs = [(Place(C, th, 0, 2, 1, -3, 1, infinite=True, name="einf"),
                 Place(Ci, th, 0, 2, 1, 1, 1, name="einf'"), [0, 1], [0, 0])]
        return f, finf, C, Ci, fins, infs, 1
    raise KeyError(name)


def unif_coords(C, B, P):
    """a basis element (or x) of order exactly 1 at P, as coordinates over B"""
    n = C.n
    for j in range(n):
        o = rr.ord_at(P, MC.col(B, j))
        if o == 1:
            return [1 if k == j else 0 for k in range(n)]
    raise RuntimeError("no basis element of order 1")


NYS = 24   # length of ys in the regenerated place witnesses


def emit_curve(name):
    f, finf, C, Ci, fins, infs, g = curve_data(name)
    B, data, _ = MC.integral_basis(C)
    cert = MC.certificate(C, B, data)
    assert not MC.check(C, cert)
    Bi = local_basis(Ci, x)
    out = [f"def C_{name} : Curve := {EM.curve_lean(C)}",
           f"def B_{name} : OrderBasis := {EM.basis_lean(C, B)}",
           f"def MC_{name} : MaxCert := {EM.maxcert_lean(C, B, cert)}",
           f"def Bi_{name} : OrderBasis := {EM.basis_lean(Ci, Bi)}",
           f"def MCi_{name} : MaxCert := {local_cert(Ci, Bi, x)}"]
    fw = []
    for k, (key, pi, pls, sep) in enumerate(fins):
        tags = []
        for (P, un, rg) in pls:
            tag = f"{name}_{P.name}"
            s = placeW(f, P, NYS, un, rg, tag, pi=pi)
            out.append(s)
            tags.append(f"PW_{tag}")
        sepl = EM.llist([EM.llist([EM.lpoly(sp.sympify(e)) for e in u]) for u in sep])
        out.append(f"def FW_{name}{k} : FibreW := ⟨{EM.lpoly(pi)}, {EM.llist(tags)}, {sepl}⟩")
        fw.append(f"FW_{name}{k}")
    tags = []
    for (Pf, Pi, un, rg) in infs:
        tag = f"{name}_{Pi.name.rstrip(chr(39))}"
        if un == "UNIF":   # the coordinates over Bi of an element of order 1
            un = unif_coords(Ci, Bi, Pi)
        out.append(placeW(finf, Pi, NYS, un, rg, tag, pi=x))
        tags.append(f"PW_{tag}")
    isep = EM.llist([EM.llist([EM.lpoly(sp.sympify(e)) for e in u]) for u in INFSEP.get(name, [])])
    out.append(f"def FWi_{name} : FibreW := ⟨{EM.lpoly(x)}, {EM.llist(tags)}, {isep}⟩")
    if name in EXTRA:
        key, pi, pls, sep = EXTRA[name]
        tags = []
        for (P, un, rg) in pls:
            tag = f"{name}_{P.name}"
            out.append(placeW(finf, P, NYS, un, rg, tag, pi=pi))
            tags.append(f"PW_{tag}")
        sepl = EM.llist([EM.llist([EM.lpoly(sp.sympify(e)) for e in u]) for u in sep])
        out.append(f"def FWt1_{name} : FibreW := ⟨{EM.lpoly(pi)}, {EM.llist(tags)}, {sepl}⟩")
    out.append(f"def S_{name} : WSupp := ⟨{EM.llist(fw)}, FWi_{name}⟩")
    return "\n\n".join(out), (C, B, Ci, fins, infs, g)


# (curve, case name, D by rr place name, fibre keys used: all fibres of the curve are listed)
CASES = [
    ("cusp", "c_zero", {}),
    ("cusp", "c_P0", {"c0": 1}),
    ("cusp", "c_2inf", {"cinf": 2}),
    ("cusp", "c_P1p_minf", {"c1p": 1, "cinf": -1}),
    ("cusp", "c_negP0", {"c0": -1}),
    ("cusp", "c_P2", {"c2": 1}),
    ("cusp", "c_mix", {"c0": 2, "c1m": -1, "c2": 1, "cinf": -2}),
    ("pic", "p_zero", {}),
    ("pic", "p_P01", {"p01": 1}),
    ("pic", "p_3inf", {"pinf": 3}),
    ("pic", "p_4inf", {"pinf": 4}),
    ("pic", "p_8inf", {"pinf": 8}),
    ("pic", "p_P0w", {"p0w": 1}),
    ("pic", "p_P1", {"p1": 1}),
    ("pic", "p_fib0_m", {"p01": -1, "p0w": -1, "pinf": 6}),
    ("pic", "p_mix", {"p01": 3, "p0w": -1, "p1": 2, "pinf": -2}),
    # G4: L(D - A) for reductions along A (pic: A = pinf; cusp: A = c0, and the degree-4 c2 control)
    ("pic", "p_red0", {"pinf": -1}),
    ("pic", "p_redP01", {"p01": 1, "pinf": -1}),
    ("pic", "p_notred", {"p01": 1, "p0w": 1, "pinf": -1}),
    ("cusp", "c_redP1p", {"c1p": 1, "c0": -1}),
    ("cusp", "c_c1p_c2", {"c1p": 1, "c2": -1}),
    ("cusp", "c_c1m_c2", {"c1m": 1, "c2": -1}),
    ("pic", "p_neg", {"p01": -1, "pinf": -1}),
    ("cusp", "c_neginf", {"cinf": -1, "c0": -1}),
    ("cusp", "c_c1p_m2c0", {"c1p": 1, "c0": -2}),
    ("pic", "p_3inf_nofib", {"pinf": 3}, "nofib"),
    # review L-2: two rational places at infinity (six), a ramified non-terminating place (ell)
    ("six", "s_zero", {}),
    ("six", "s_infs", {"sinfp": 1, "sinfm": 1}),
    ("six", "s_3infp", {"sinfp": 3}),
    ("six", "s_infp_minfm", {"sinfp": 1, "sinfm": -1}),
    ("six", "s_mix", {"s01": 2, "sinfp": 2, "sinfm": -1}),
    ("six", "s_red0", {"sinfp": -1}),
    ("ell", "e_zero", {}),
    ("ell", "e_3P0", {"e0": 3}),
    ("ell", "e_P0_minf", {"e0": 1, "einf": -1}),
    ("ell", "e_2P0_m2inf", {"e0": 2, "einf": -2}),
    ("ell", "e_P1", {"e1": 1}),
    ("ell", "e_mix", {"e0": 5, "e1": -1, "einf": 1}),
]

# forgeries (rule 9b): (base case, kind); every witness the forger can supply is rebuilt, including
# L from the band matrices of the forged data (inverted when invertible)
FORGE = [
    ("p_8inf", "drop"), ("p_8inf", "extra"), ("p_8inf", "move"),
    ("p_mix", "timespi0"), ("p_mix", "divpi0"), ("p_mix", "timespi0_dadj"),
    ("p_P1", "allpi1_dadj"), ("c_mix", "nonreduced"), ("c_P2", "drop"),
    ("p_4inf", "wrongD"), ("c_2inf", "wrongD"), ("p_mix", "timesrho"),
    ("p_mix", "allpi0_dadj"), ("p_fib0_m", "allpi0_dadj"), ("c_P0", "allpi0_dadj"),
    ("c_mix", "allpi1_dadj"), ("p_mix", "timespi1_dadj"),
]


def all_fibres(curve):
    _, _, C, Ci, fins, infs, g = curve_data(curve)
    return C, Ci, fins, infs, g


def produce_case(curve, D, nofib=False, cache={}):
    if curve not in cache:
        f, finf, C, Ci, fins, infs, g = curve_data(curve)
        B, _, _ = MC.integral_basis(C)
        fibs = [Fibre(Apoly(pi), [P for (P, _, _) in pls]) for (_, pi, pls, _) in fins]
        finf_rr = Fibre(None, [Pf for (Pf, _, _, _) in infs])
        cache[curve] = (C, B, fibs, finf_rr, g)
    C, B, fibs, finf_rr, g = cache[curve]
    if nofib:
        fibs = []
    cert = rr.produce(C, B, fibs, finf_rr, D)
    rr.check(C, B, fibs, finf_rr, D, cert)
    return C, B, fibs, finf_rr, g, cert


def main_data():
    print("-- Generated by scripts/gc/prod.py (untrusted data for the checkers).\n")
    print("namespace Risch.GC\n\nopen CompPoly\n")
    meta = {}
    for curve in ["cusp", "pic", "six", "ell"]:
        s, _ = emit_curve(curve)
        print(s + "\n")
    print("def S_pic_nofib : WSupp := ⟨[], FWi_pic⟩\n")
    for case in CASES:
        curve, name, D = case[:3]
        nofib = len(case) > 3
        C, B, fibs, finf_rr, g, cert = produce_case(curve, D, nofib)
        print(mults_lean(fibs, finf_rr, D, name))
        print(lcert_lean(C, B, fibs, finf_rr, D, cert, name) + "\n")
        ell = sum(max(0, dj + 1) for dj in cert["d"])
        meta[name] = dict(curve=curve, d=cert["d"], ell=ell, nfib=len(fibs),
                          supp=f"S_{curve}_nofib" if nofib else f"S_{curve}")
    caseD = {c[1]: (c[0], c[2]) for c in CASES}
    for base, kind in FORGE:
        curve, D = caseD[base]
        C, B, fibs, finf_rr, g, cert = produce_case(curve, D)
        v, d = list(cert["v"]), list(cert["d"])
        n = C.n
        D2 = dict(D)
        jmax = max(range(n), key=lambda j: d[j])
        jmin = min(range(n), key=lambda j: d[j])
        if kind == "drop":
            d[jmax] -= 1
        elif kind == "extra":
            d[jmax] += 1
        elif kind == "move":
            d[jmax] -= 1; d[jmin] += 1
        elif kind.startswith("timespi"):
            k = int(kind[len("timespi")])
            v[0] = rr.scal(K.convert(fibs[k].pi), v[0])
            if kind.endswith("dadj"):
                d[0] -= fibs[k].degpi()
        elif kind.startswith("divpi"):
            k = int(kind[len("divpi")])
            v[0] = rr.scal(K.one / K.convert(fibs[k].pi), v[0])
        elif kind.startswith("allpi"):
            k = int(kind[len("allpi")])
            v = [rr.scal(K.one / K.convert(fibs[k].pi), vj) for vj in v]
            d = [dj + fibs[k].degpi() for dj in d]
        elif kind == "timesrho":   # rho = x - 2, a prime not in Pi; d_0 adjusted so infinity is consistent
            v[0] = rr.scal(K.convert(Apoly(x - 2)), v[0])
            d[0] -= 1
        elif kind == "nonreduced":
            v[0] = rr.vadd(v[0], rr.scal(rr.Kpow_x(max(d) - min(d) + 2), v[1]))
        elif kind == "wrongD":
            P0 = (fibs[0].places + finf_rr.places)[0] if fibs else finf_rr.places[0]
            D2[P0.name] = D2.get(P0.name, 0) + 1
        fc = rr.finish(C, B, fibs, finf_rr, D2 if kind == "wrongD" else D, v, d, lenient=True)
        name = f"F_{base}_{kind}"
        print(mults_lean(fibs, finf_rr, D2 if kind == "wrongD" else D, name + "_M"))
        print(lcert_lean(C, B, fibs, finf_rr, D, fc, name) + "\n")
        meta[name] = dict(curve=curve, d=fc["d"], ell=None, nfib=len(fibs), mults=name + "_M", forge=True)
    print("end Risch.GC")
    json.dump(meta, open("meta.json", "w"), indent=1)   # in the current directory


def parse_lean_list(s):
    """parse a Lean `List (List ℚ)` printed by #eval into lists of Fractions"""
    from fractions import Fraction
    s = s.strip()
    js = s.replace("[", "[").replace("]", "]")
    import re
    js = re.sub(r"(-?\d+)/(\d+)", r'"\1/\2"', js)
    js = re.sub(r'(?<!["/\d])(-?\d+)(?![/\d"])', r'"\1"', js)
    data = json.loads(js)
    return [[Fraction(v) for v in col] for col in data]


def main_linv(path):
    """read `NAME|fib|k|<cols>` and `NAME|inf|<cols>` lines; print the L literals"""
    out = {}
    for line in open(path):
        line = line.strip().strip('"')
        if "|" not in line:
            continue
        parts = line.split("|")
        name, kind = parts[0], parts[1]
        cols = parse_lean_list(parts[-1])
        Psi = sp.Matrix(len(cols[0]) if cols else 0, len(cols),
                        lambda r, c: sp.Rational(cols[c][r].numerator, cols[c][r].denominator))
        if Psi.shape[0] == Psi.shape[1] and Psi.det() != 0:
            Li = Psi.inv()
        else:
            # a forger's best: one row per column, with that column's diagonal entry 1
            # (L Psi = I is impossible; the diagonal alone is not)
            Li = sp.zeros(Psi.shape[1], Psi.shape[0])
            for a in range(Psi.shape[1]):
                col = Psi[:, a]
                nn = (col.T * col)[0, 0]
                if nn != 0:
                    Li[a, :] = (col / nn).T
        rows = "[]" if Li is None else EM.llist(
            [EM.llist([EM.lq(Li[a, b]) for b in range(Li.shape[1])]) for a in range(Li.shape[0])])
        out.setdefault(name, {"fib": {}, "inf": None})
        if kind == "fib":
            out[name]["fib"][int(parts[2])] = rows
        else:
            out[name]["inf"] = rows
    for name, v in out.items():
        fibs = EM.llist([v["fib"][k] for k in sorted(v["fib"])])
        print(f"def LCL_{name} : LCert := {{ LC_{name} with L := {fibs}, Linf := {v['inf']} }}")


if __name__ == "__main__":
    if "--linv" in sys.argv:
        main_linv(sys.argv[sys.argv.index("--linv") + 1])
    else:
        main_data()
