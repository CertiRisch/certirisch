"""ADR 0015 S3 (signed off 2026-11-10): the log-part producer over a quadratic field (untrusted),
from the prototype notes/research/adr15-producer-proto.py.

For an integrand A + B*y on y^2 = P (ADR 0011's class) that ADR 0013's run refuses because the
odd part's residues are irrational, find a certificate for ADR 0015's run `rischHypK` over
K = Q(sqrt d): (w, [(c, a, b)]) with c in K, w, a, b in K(x), and

  B = w' + w*P'/(2P) + sum c * 2*(a*(b' + b*P'/(2P)) - a'*b)/(a^2 - b^2*P)   (checkLogK, in K(x)).

Method (the prototype's): Hermite reduction over Q (ADR 0013's hermite_simple); the residues and
their field (`classify`: quadratic, d); each residue rho = r0 + r1*sqrt(d) split into two divisors
with rational coefficients, E0 (fixed by conjugation) and E1 (negated by it); for each, u over K
with div u = m*E by linear algebra (the finite places, and the places over infinity in either
orientation), checked exactly (the norm, and the order at infinity); c0 = +-1/(m*M),
c1 = +-sqrt(d)/(m*M); the rational remainder's algebraic part by stage 2a's producer; the identity
checked exactly over K. Lean decides: every certificate is re-checked by `rischHypK`.

Usage: ~/venvs/risch/bin/python -I scripts/hyp_k_producer.py --selftest
(run by hand before front-end merges; the lead, 2026-11-10)
"""
import itertools
import sys
from pathlib import Path

import sympy as sp
from sympy.polys.matrices import DomainMatrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
import g0k_frontend as GK  # noqa: E402
import hyp_frontend as H  # noqa: E402
import hyp_log_producer as HL  # noqa: E402

x = H.x
z = sp.Symbol("z")


def sqfree_int(q):
    q = sp.Rational(q)
    n = int(q.p) * int(q.q)
    s = -1 if n < 0 else 1
    m = 1
    for p, e in sp.factorint(abs(n)).items():
        if e % 2:
            m *= p
    return s * m


# ---------------------------------------------------------------------------------------------
# The residues, and their field
# ---------------------------------------------------------------------------------------------

def remainder_q(P, B):
    """ADR 0013's step 1 over Q (its `hermite_simple`): (h, c_r, G, Dn) with c_r = G/Dn, or None."""
    c = sp.cancel(B * P)
    h, _ = HL.hermite_simple(c, P)
    if h is None:
        return None
    cr = sp.cancel(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)
    G, Dn = sp.fraction(cr)
    return h, cr, sp.expand(G), sp.expand(Dn)


def residue_minpolys(P, G, Dn):
    """For each irreducible factor q of Dn over Q: the minimal polynomials over Q of the residues
    at the places over its roots (the factors of Res_x(q, z^2*P - s^2), s = G/Dn' mod q)."""
    out = []
    for q, _ in sp.factor_list(Dn, x)[1]:
        if sp.degree(q, x) <= 0:
            continue
        s = sp.rem(sp.expand(G * sp.invert(sp.diff(Dn, x), q, x)), q, x)
        R = sp.resultant(sp.Poly(q, x), sp.Poly(sp.expand(z ** 2 * P - s ** 2), x))
        facs = [f for f, _ in sp.factor_list(sp.Poly(R, z).as_expr(), z)[1]]
        out.append((q, s, facs))
    return out


def classify(P, B):
    """('rational' | ('quadratic', d) | 'larger' | reason)."""
    r = remainder_q(P, B)
    if r is None:
        return "no hermite", None
    h, cr, G, Dn = r
    ds = set()
    larger = False
    for q, s, facs in residue_minpolys(P, G, Dn):
        for f in facs:
            deg = sp.degree(f, z)
            if deg == 1:
                continue
            if deg == 2:
                a2, a1, a0 = [sp.Rational(c) for c in sp.Poly(f, z).all_coeffs()]
                ds.add(sqfree_int(a1 ** 2 - 4 * a2 * a0))
            else:
                larger = True
    d = int(sp.degree(P, x))
    if d % 2 == 0:
        poly_part = sp.quo(G, Dn, x)
        rinf = H.res_inf_q(P, sp.expand(poly_part))
        lc = sp.Poly(P, x).LC()
        if rinf != 0 and not sp.sqrt(lc).is_Rational:
            ds.add(sqfree_int(lc))
    ds.discard(1)
    if larger:
        return "larger", None
    if not ds:
        return "rational", None
    if len(ds) > 1:
        return "two quadratic fields", sorted(ds)
    return "quadratic", ds.pop()


# ---------------------------------------------------------------------------------------------
# Linear algebra over K (or GF(p)): u = a + b*y with prescribed zeros
# ---------------------------------------------------------------------------------------------

def field(d):
    return sp.QQ if d == 1 else sp.QQ.algebraic_field(sp.sqrt(d))


def sqrt_mod_K(Pp, q, v0, e):
    """v with v^2 = P mod q^e, v = v0 mod q (Hensel), Polys over the same domain."""
    v = v0
    mod = q
    for _ in range(e - 1):
        mod = mod * q
        inv = (2 * v).invert(mod)
        v = (v - (v ** 2 - Pp) * inv).rem(mod)
    return v


def sqrtP_coeffs(P, K, n):
    """The first n coefficients s_0.. of sqrt(P) = sum_k s_k x^(d/2 - k) at one place over
    infinity (even deg P, sqrt(lc) in K), as K elements."""
    d = int(sp.degree(P, x))
    u = sp.Symbol("u")
    S = sp.series(sp.sqrt(sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u)))), u, 0, n + 1).removeO()
    return [K.from_sympy(sp.nsimplify(S.coeff(u, k))) for k in range(n)]


def find_u_K(P, comps, Kinf, m, K, extra=0, inf_sign=1):
    """u = a + b*y over K with a + b*v_q = 0 mod q^(m k) for each (q, v, k) (q, v Polys over K) and
    m*Kinf zeros at one place over infinity; None if no nonzero solution. (ADR 0013's find_u, with
    the linear map built column by column.)"""
    d = int(sp.degree(P, x))
    Pp = sp.Poly(P, x, domain=K)
    Dm = sum(q.degree() * m * k for q, _, k in comps)
    Kz = Kinf * m
    if d % 2 == 0:
        if (Dm + Kz) % 2:
            return None
        A = (Dm + Kz) // 2 + extra
        Bd = A - d // 2
    else:
        if Kz:
            return None
        A = Dm // 2 + extra
        Bd = (Dm - d) // 2 + extra
    if Bd < 0:
        return None
    rows_per = []
    mods = []
    for q, v, k in comps:
        mod = q ** (m * k)
        vv = sqrt_mod_K(Pp, q, v, m * k)
        mods.append((mod, vv))
    cols = []
    X = sp.Poly(x, x, domain=K)
    for i in range(A + 1):
        col = []
        for mod, vv in mods:
            r = (X ** i).rem(mod)
            col += [r.nth(j) for j in range(mod.degree())]
        cols.append(col)
    for j in range(Bd + 1):
        col = []
        for mod, vv in mods:
            r = ((X ** j) * vv).rem(mod)
            col += [r.nth(t) for t in range(mod.degree())]
        cols.append(col)
    if Kz:
        s = sqrtP_coeffs(P, K, A + 2)
        # a - b*sqrt(P): the coefficients of x^A, ..., x^(A-Kz+1) vanish
        for idx in range(A + 1):
            pass
        inf_rows = []
        for t in range(Kz):
            e = A - t
            row = [K.one if i == e else K.zero for i in range(A + 1)]
            # b_j x^j * s_k x^(d/2-k): exponent j + d/2 - k = e -> k = j + d/2 - e
            for j in range(Bd + 1):
                k = j + d // 2 - e
                row.append(-inf_sign * s[k] if 0 <= k < len(s) else K.zero)
            inf_rows.append(row)
        for c_i, col in enumerate(cols):
            col += [inf_rows[t][c_i] for t in range(Kz)]
    nrows = len(cols[0]) if cols else 0
    if nrows == 0:
        vec = [K.one] + [K.zero] * (len(cols) - 1)
    else:
        M = DomainMatrix([[K.convert(cols[c][r]) for c in range(len(cols))] for r in range(nrows)],
                         (nrows, len(cols)), K)
        ns = M.nullspace()
        if ns.shape[0] == 0:
            return None
        nm = ns.to_Matrix()
        vecs = [list(nm.row(i)) for i in range(nm.rows)]
        # an odd divisor needs b != 0: a basis vector with b = 0 (e.g. u = 1) is useless, so try
        # each basis vector with b != 0, then their sum
        vecs = vecs + [[sum(col) for col in zip(*vecs)]] if len(vecs) > 1 else vecs
        out = []
        for vec in vecs:
            vec = [K.convert(K.from_sympy(e)) for e in vec]
            a = sp.Poly.from_list(list(reversed(vec[:A + 1])), x, domain=K)
            b = sp.Poly.from_list(list(reversed(vec[A + 1:])), x, domain=K)
            if not b.is_zero:
                out.append((a, b))
        return out or None
    a = sp.Poly.from_list(list(reversed(vec[:A + 1])), x, domain=K)
    b = sp.Poly.from_list(list(reversed(vec[A + 1:])), x, domain=K)
    if b.is_zero:
        return None
    return [(a, b)]


# ---------------------------------------------------------------------------------------------
# The certificate over K
# ---------------------------------------------------------------------------------------------

def to_sym(K, p: sp.Poly):
    return sp.expand(p.as_expr())


def g_of(a, b, P):
    w0 = sp.diff(P, x) / (2 * P)
    N = sp.expand(a ** 2 - b ** 2 * P)
    return sp.cancel(2 * (a * (sp.diff(b, x) + b * w0) - sp.diff(a, x) * b) / N, extension=True)


def places_K(P, G, Dn, d):
    """[(q over K, v0 over K, rho in K)] for every place over a root of Dn (q irreducible over K),
    or None if a residue is outside K."""
    K = field(d)
    out = []
    Dnp = sp.Poly(Dn, x, domain=K)
    Gp = sp.Poly(G, x, domain=K)
    Pp = sp.Poly(P, x, domain=K)
    dD = Dnp.diff(x)
    for q, _ in Dnp.factor_list()[1]:
        if q.degree() <= 0:
            continue
        q = q.monic()
        s = (Gp * dD.invert(q)).rem(q)
        r2 = (s ** 2 * Pp.invert(q)).rem(q)
        if r2.degree() > 0:
            return None
        kap = K.to_sympy(K.convert(r2.LC())) if not r2.is_zero else sp.Integer(0)
        rho = sp.sqrt(kap)
        rho = sp.nsimplify(sp.radsimp(rho))
        try:
            rhoK = K.from_sympy(rho)
        except Exception:  # noqa: BLE001
            return None
        if K.to_sympy(rhoK) ** 2 - kap != 0 and sp.simplify(K.to_sympy(rhoK) ** 2 - kap) != 0:
            return None
        v0 = (s * sp.Poly(1 / rho, x, domain=K)).rem(q) if rho != 0 else None
        out.append((q, v0, rho))
    return out


def split_rho(rho, d):
    """rho = r0 + r1*sqrt(d), r0, r1 rational."""
    e = sp.expand(sp.radsimp(rho))
    r1 = e.coeff(sp.sqrt(d))
    r0 = sp.expand(e - r1 * sp.sqrt(d))
    return sp.Rational(sp.nsimplify(r0)), sp.Rational(sp.nsimplify(r1))


def component_u(P, places, coefs, rinf_coef, K, max_m=12):
    """Candidates u with div u = m*E for E = sum coef*[place] (+ rinf_coef at a place over
    infinity, either one: the orientation of the residue at infinity is left to the final exact
    check); a list of (m, M, a, b), at most one per orientation."""
    return [c for sg in ((1, -1) if rinf_coef else (1,))
            for c in [_component_u(P, places, coefs, rinf_coef, K, max_m, sg)] if c]


def _component_u(P, places, coefs, rinf_coef, K, max_m, inf_sign):
    nz = [(q, v0, r) for (q, v0, _), r in zip(places, coefs) if r != 0]
    rs = [abs(r) for _, _, r in nz] + ([abs(rinf_coef)] if rinf_coef else [])
    if not rs:
        return None
    M = sp.ilcm(1, 1, *[sp.Rational(r).q for r in rs])
    for m in range(1, max_m + 1):
        comps = [(q, v0 if r > 0 else -v0, int(abs(r) * M)) for q, v0, r in nz]
        Kinf = int(abs(rinf_coef) * M) if rinf_coef else 0
        target = sp.Poly(1, x, domain=K)
        for q, _, k in comps:
            target = target * q ** (m * k)
        Pp = sp.Poly(P, x, domain=K)
        for extra in range(0, 3):
            for a, b in find_u_K(P, comps, Kinf, m, K, extra, inf_sign) or []:
                N = a ** 2 - b ** 2 * Pp
                # div u = m*E exactly (and poles only at infinity): N(u) = const * prod q^(m k)
                if N.is_zero or N.degree() != target.degree() or not N.rem(target).is_zero:
                    continue
                # and exactly m*Kinf at infinity: ord(inf+) - ord(inf-) = 2*max(deg a, deg b + d/2) - deg N
                dP = Pp.degree()
                if dP % 2 == 0:
                    top = max(a.degree() if not a.is_zero else -1, b.degree() + dP // 2)
                    if 2 * top - N.degree() != m * Kinf:
                        continue
                lc = a.LC() if not a.is_zero else b.LC()      # log(k*u)' = log(u)': normalize
                return m, M, a.quo_ground(lc), b.quo_ground(lc)
    return None


def certify_K(P, B, d):
    """('integral', (w, [(c, a, b)])) over K = Q(sqrt d), ('notElementary', ...), or (None, why)."""
    K = field(d)
    sd = sp.sqrt(d)
    r = remainder_q(P, B)
    if r is None:
        return None, "hermite"
    h, cr, G, Dn = r
    places = places_K(P, G, Dn, d) if sp.degree(Dn, x) > 0 else []
    if places is None:
        return None, "a residue outside K"
    deg = int(sp.degree(P, x))
    rinf = 0
    if deg % 2 == 0:
        poly_part = sp.quo(G, Dn, x)
        rinf_q = H.res_inf_q(P, sp.expand(poly_part))
        if rinf_q != 0:
            rinf = sp.radsimp(sp.Rational(rinf_q) / sp.sqrt(sp.Poly(P, x).LC()))
    split = [split_rho(rho, d) for _, _, rho in places]
    r0s = [a for a, _ in split]
    r1s = [b for _, b in split]
    i0, i1 = split_rho(rinf, d) if rinf != 0 else (0, 0)
    # the place over infinity: find_u_K puts the zeros at the place where sqrt(P) ~ +sqrt(lc) x^(d/2)
    terms = []
    for coefs, cinf, unit in ((r0s, i0, sp.Integer(1)), (r1s, i1, sd)):
        if not any(coefs) and not cinf:
            continue
        cus = component_u(P, places, coefs, cinf, K)
        if not cus:
            return None, "no u (up to m = 12)"
        terms.append([(unit / (m * M), to_sym(K, a), to_sym(K, b)) for m, M, a, b in cus])
    if not terms:
        return None, "no residues"
    w0 = sp.diff(P, x) / (2 * P)
    for terms, signs in ((ts, sg) for ts in itertools.product(*terms)
                         for sg in itertools.product((1, -1), repeat=len(ts))):
        gs = [g_of(a, b, P) for _, a, b in terms]
        logpart = sp.cancel(sum(sg * c * g for sg, (c, _, _), g in zip(signs, terms, gs)),
                            extension=True)
        Bres = sp.cancel(sp.radsimp(B - logpart), extension=True)
        if Bres.has(sd) or any(a.is_Pow and a.exp == sp.Rational(1, 2) for a in Bres.atoms(sp.Pow)):
            continue
        hh = H.hermite(sp.cancel(Bres * P), P)
        if hh is None:
            continue
        crr = H.cr_of(Bres, P, hh)
        if sp.fraction(crr)[1].free_symbols:
            continue
        if deg % 2 == 0 and H.res_inf_q(P, crr) != 0:
            continue
        kind, wb = H.lin_witness(P, crr)
        logs = [(sg * c, a, b) for sg, (c, a, b) in zip(signs, terms)]
        if kind == "sol":
            w = sp.cancel(hh + wb)
            chk = sp.cancel(sp.radsimp(sp.diff(w, x) + w * w0 + logpart - B), extension=True)
            if chk == 0:
                return "integral", (w, logs)
        else:
            return "notElementary", (0, logs, (hh, wb))
    return None, "no residue-free remainder"


# ---------------------------------------------------------------------------------------------
# Lean text
# ---------------------------------------------------------------------------------------------

D_VALUES = (-1, 2, 3, 5)     # the fields with `Fact (¬ IsSquare d)` instances in LEAN_HEADER


def _rf(e, K):
    num, den = sp.fraction(sp.cancel(sp.together(e), extension=True))
    return GK.RF(K, sp.Poly(sp.expand(num).subs(x, GK.t), GK.t, domain=K),
                 sp.Poly(sp.expand(den).subs(x, GK.t), GK.t, domain=K))


def lean_certK(P, d, cert) -> str:
    """The certificate as a `HypLogCertK (QF d)` literal (the curve part: P's Bezout pair over Q)."""
    K = field(d)
    w, logs = cert
    s, t = HL.bezout(P)
    lt = ", ".join(f"⟨{GK.lean_K(K, d, K.from_sympy(sp.nsimplify(c)))}, {GK.lean_rfK(_rf(a, K), d)}, "
                   f"{GK.lean_rfK(_rf(b, K), d)}⟩" for c, a, b in logs)
    return (f"(⟨{H.lean_lvl(s)}, {H.lean_lvl(t)}, {GK.lean_rfK(_rf(w, K), d)},\n"
            f"      [{lt}]⟩ : HypLogCertK (QF ({d})))")


LEAN_HEADER = """import Risch

/-! Generated by scripts/run_hypcorpus.py --kstage (ADR 0015 S3); do not edit by hand. -/

open Risch Risch.G0 Risch.G0K Risch.Hyp Risch.HypK

local notation "X" => Lvl.x 0
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (2 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (3 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (5 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

def kkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → String
  | .base _ => "base"
  | .integralLogK .. => "integralLogK"
  | .refused _ _ r => s!"refused {repr r}"

/-- `rischHypK` with no stage-2a or ADR 0013 certificate (both refuse these entries). -/
def krun {K : Type} [Field K] [DecidableEq K] [CharZero K] (inp : HypInput)
    (c : HypLogCertK K) : String :=
  kkind (rischHypK (fun _ => none) (fun _ => none) (fun _ => some c) inp)
"""


SELFTEST = (["1/(x*sqrt(x**3-1))", "1/(x**4*sqrt(x**3-1))", "1/(x*sqrt(x**6+2))",
             "x**2/(sqrt(x**4-1)*(x**4+1))", "(3*x**2+2)*sqrt(x**4+5)/x**7", "x/sqrt(1-x**4)"],
            ["1/((x+3)*sqrt(x**3+1))", "1/(x*sqrt(x**3+1))"])


def selftest():
    """ADR 0015's six path entries (Appendix B) certify and pass the exact check; negative
    controls: an infinite-order special entry, and a rational-residue entry (ADR 0013's class,
    not this producer's) are not certified."""
    honest, negative = SELFTEST
    bad = 0
    for text in honest + negative:
        pr = H.translate(H.g0.parse(text))
        cls, d = classify(pr.P, pr.B)
        kind = certify_K(pr.P, pr.B, d)[0] if cls == "quadratic" else None
        ok = (kind == "integral") == (text in honest)
        if ok and kind == "integral":
            lean_certK(pr.P, d, certify_K(pr.P, pr.B, d)[1])
        bad += not ok
        print(("ok  " if ok else "FAIL"), text, cls, d, kind, flush=True)
    print("selftest failures:", bad)
    return bad


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(1 if selftest() else 0)
