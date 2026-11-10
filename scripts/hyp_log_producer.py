"""ADR 0013 S3 (signed off 2026-11-10): the log-part producer (untrusted), from the prototype
notes/research/adr13-producer-proto.py.

For an integrand A + B*y on y^2 = P (ADR 0011's class) that stage 2a refuses, find a certificate
for ADR 0013's run `rischHypB`:
- integralLog: (w, [(c, a, b)]) with  B = w' + w*P'/(2P) + sum c*logOdd(a, b)  (checkLog);
- notElementaryLog: (0, [(c, a, b)], (h, lam)): the remainder B - sum c*logOdd is residue-free
  and stage 2a's inconsistency vector lam (with Hermite part h) refutes it (checkRem).
Residues only at infinity (even deg P, square leading coefficient): the Pell path, a unit a + b*y
from the continued fraction of sqrt(P). Otherwise Hermite reduction to simple finite poles, the
residues (rational, else refuse), one u with div(u) = m*E by linear algebra, c = 1/(m*M), and the
rest by stage 2a's producer. Lean decides: every certificate is re-checked by `rischHypB`.

Usage: ~/venvs/risch/bin/python -I scripts/hyp_log_producer.py --selftest
(run by hand before front-end merges; the lead, 2026-11-10)
"""
import sys
from pathlib import Path
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hyp_frontend as H  # noqa: E402

x = H.x


def hermite_simple(c, P):
    """h with c_r = c - (2P h' + P' h)/2 having a squarefree denominator coprime to P."""
    num, den = sp.fraction(sp.cancel(c))
    E, D = sp.Integer(1), sp.Integer(1)
    for q, k in sp.factor_list(den)[1]:
        if sp.rem(P, q, x) == 0:
            E *= q ** k
        else:
            E *= q ** (k - 1); D *= q
    E, D = sp.expand(E), sp.expand(D)
    if sp.degree(E, x) <= 0:
        return sp.Integer(0), D
    deg_n = int(max(sp.degree(num, x), 0) + sp.degree(den, x) + sp.degree(P, x) + 2)
    cs = sp.symbols(f"n0:{deg_n + 1}")
    h = sum(ci * x ** i for i, ci in enumerate(cs)) / E
    cr = sp.together((c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2) * D)
    N, Dn = sp.fraction(cr)
    r = sp.Poly(sp.rem(sp.expand(N), sp.expand(Dn), x), x)
    sol = sp.solve(r.coeffs(), cs, dict=True)
    if not sol:
        return None, D
    s = {ci: sol[0].get(ci, 0) for ci in cs}
    return sp.cancel(h.subs(s).subs({ci: 0 for ci in cs})), D


def sqrt_mod(P, q, v0, e):
    """v with v^2 = P mod q^e, v = v0 mod q (Hensel)."""
    v = sp.Poly(v0, x)
    Pp, qq = sp.Poly(P, x), sp.Poly(q, x)
    mod = qq
    for _ in range(e - 1):
        mod = mod * qq
        # v <- v - (v^2 - P)/(2v) mod mod
        inv = sp.invert(sp.Poly(2 * v.as_expr(), x).as_expr(), mod.as_expr(), x)
        v = sp.Poly(sp.rem(sp.expand(v.as_expr() - (v.as_expr() ** 2 - P) * inv), mod.as_expr(), x), x)
    return v.as_expr()


def find_u(P, comps, K, m, extra=0):
    """u = a + b*y with a + b*v_q = 0 mod q^(m k_q) for each (q, v, k) and K zeros at one place
    at infinity (even deg P, lc a square); None if the system has no nonzero solution."""
    d = int(sp.degree(P, x))
    Dm = sum(int(sp.degree(q, x)) * m * k for q, _, k in comps)
    if d % 2 == 0:
        if (Dm + K) % 2:
            return None
        A = (Dm + K) // 2 + extra
        Bd = A - d // 2
    else:
        if K:
            return None
        A = Dm // 2 + extra
        Bd = (Dm - d) // 2 + extra
    if Bd < 0:
        return None
    ac = sp.symbols(f"a0:{A + 1}"); bc = sp.symbols(f"b0:{Bd + 1}")
    a = sum(c * x ** i for i, c in enumerate(ac)); b = sum(c * x ** i for i, c in enumerate(bc))
    eqs = []
    for q, v, k in comps:
        mod = sp.expand(q ** (m * k))
        vv = sqrt_mod(P, q, v, m * k)
        r = sp.Poly(sp.rem(sp.expand(a + b * vv), mod, x), x)
        eqs += list(r.coeffs()) if not r.is_zero else []
    if d % 2 == 0 and K:
        lc = sp.Poly(P, x).LC()
        u = sp.Symbol("u")
        S = sp.series(sp.sqrt(sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u)))), u, 0, A + 2).removeO()
        # sqrt(P) = x^(d/2) * S(1/x); a - b*sqrt(P): coefficients of x^A ... x^(A-K+1) vanish
        expr = sp.expand(a - b * (x ** (d // 2)) * S.subs(u, 1 / x))
        for j in range(A, A - K, -1):
            eqs.append(expr.coeff(x, j))
    unknowns = list(ac) + list(bc)
    if not eqs:
        sol = [{}]
    else:
        M = sp.Matrix([[sp.expand(e).coeff(un) for un in unknowns] for e in eqs])
        ns = M.nullspace()
        if not ns:
            return None
        vec = ns[0]
        sol = [dict(zip(unknowns, vec))]
    aa, bb = sp.expand(a.subs(sol[0])), sp.expand(b.subs(sol[0]))
    aa = aa.subs({c: 0 for c in unknowns}); bb = bb.subs({c: 0 for c in unknowns})
    if aa == 0 and bb == 0:
        return None
    return aa, bb


def g_of(a, b, P):
    """the odd part of u'/u - (sigma u)'/(sigma u), as G with that = G*y."""
    w0 = sp.diff(P, x) / (2 * P)
    N = sp.expand(a ** 2 - b ** 2 * P)
    return sp.cancel(2 * (a * (sp.diff(b, x) + b * w0) - sp.diff(a, x) * b) / N)


def certify(P, B):
    """Residues only at infinity: the Pell path; else the general path. Returns (kind, cert, why)."""
    if int(sp.degree(P, x)) % 2 == 0:
        k, c, why = certify_pell(P, B)
        if k:
            return k, c, why
    return certify_general(P, B)


def certify_general(P, B):
    """(w, [(c, a, b)]) with B = w' + w*w0 + sum c * g(a, b), or None."""
    w0 = sp.diff(P, x) / (2 * P)
    c = sp.cancel(B * P)
    h, D = hermite_simple(c, P)
    if h is None:
        return None, None, "hermite"
    cr = sp.cancel(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)     # c_r / y remains
    G, Dn = sp.fraction(sp.cancel(cr))                                       # c_r = G / Dn
    comps, resid = [], []
    for q, _ in sp.factor_list(Dn)[1]:
        if sp.degree(q, x) <= 0:
            continue
        # residue at the place over a root of q with y = s/rho: rho; s(a) = G(a)/Dn'(a)
        Q = sp.Poly(q, x)
        s = sp.rem(sp.expand(G * sp.invert(sp.diff(Dn, x), q, x)), q, x)
        r2 = sp.rem(sp.expand(s ** 2 * sp.invert(P, q, x)), q, x)          # rho^2 mod q
        r2 = sp.nsimplify(r2)
        if not r2.is_Rational:
            return None, None, "irrational residue"
        rho = sp.sqrt(r2)
        if not rho.is_Rational:
            return None, None, "irrational residue"
        v0 = sp.rem(sp.expand(s / rho), q, x)
        comps.append((q, v0, rho))
    d = int(sp.degree(P, x))
    rinf = H.res_inf_q(P, sp.expand(cr * 1)) if (d % 2 == 0 and sp.fraction(sp.cancel(cr))[1].free_symbols == set()) else None
    # the residue at infinity: from the remainder's polynomial part
    if d % 2 == 0:
        poly_part = sp.quo(G, Dn, x)
        rest = sp.cancel(cr - poly_part)
        lc = sp.Poly(P, x).LC()
        rinf = H.res_inf_q(P, sp.expand(poly_part))
        if rinf != 0 and not sp.sqrt(lc).is_Rational:
            return None, None, "irrational residue at infinity"
        # the simple-pole part's residue at infinity: sum of finite residues (residue theorem) is
        # accounted for by the divisor's degree; we rely on the final check instead
        rinf_val = rinf / sp.sqrt(lc) if rinf != 0 else 0
    else:
        rinf_val = 0
    rhos = [abs(r) for _, _, r in comps] + ([abs(rinf_val)] if rinf_val != 0 else [])
    if not rhos:
        return None, None, "no residues"
    Mden = sp.ilcm(1, 1, *[sp.Rational(r).q for r in rhos])
    base = sp.Rational(1, 1)
    for m in range(1, 13):
        for sgn in (1, -1):
            comps_k = [(q, v0 if r > 0 else -v0, int(abs(r) * Mden)) for q, v0, r in comps]
            K = int(abs(rinf_val) * Mden) * m if rinf_val != 0 else 0
            for extra in range(0, 3):
                found = find_u(P, comps_k, K, m, extra)
                if not found:
                    continue
                a, b = found
                if sgn < 0:
                    b = -b
                cc = sp.Rational(1, m * Mden)
                g = g_of(a, b, P)
                for cand in (cc, -cc):
                    Bres = sp.cancel(B - cand * g)
                    cres = sp.cancel(Bres * P)
                    hh = H.hermite(cres, P)
                    if hh is None:
                        continue
                    crr = H.cr_of(Bres, P, hh)
                    if sp.fraction(crr)[1].free_symbols:
                        continue
                    if d % 2 == 0 and H.res_inf_q(P, crr) != 0:
                        continue
                    kind, wb = H.lin_witness(P, crr)
                    if kind == "sol":
                        w = sp.cancel(hh + wb)
                        # final check
                        lhs = sp.cancel(sp.diff(w, x) + w * w0 + cand * g - B)
                        if lhs == 0:
                            return "integral", (w, [(cand, a, b)]), f"m={m}"
                    else:
                        # the remainder is residue-free and has no w: stage 2a refutes it
                        return "notElementary", (0, [(cand, a, b)], (hh, wb)), f"m={m}, remainder incons"
    return None, None, "no certificate up to m = 12 (no u, or no residue-free remainder)"


def pell(P, steps=300):
    """The polynomial Pell equation a^2 - P*b^2 = const (deg P even, lc a square), by the continued
    fraction of sqrt(P) over Q((1/x)) (states (r + sqrt P)/s); None if no constant s appears."""
    d = int(sp.degree(P, x)); u = sp.Symbol("u")
    S = sp.series(sp.sqrt(sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u)))), u, 0, d // 2 + 1).removeO()
    e = sp.expand(x ** (d // 2) * S.subs(u, 1 / x))
    fl = sum(t for t in sp.Add.make_args(e) if not t.has(1 / x))     # the polynomial part of sqrt(P)
    r, s = sp.Integer(0), sp.Integer(1)
    p0, p1, q0, q1, a = sp.Integer(1), fl, sp.Integer(0), sp.Integer(1), fl
    for i in range(steps):
        r = sp.expand(a * s - r)
        s = sp.cancel((P - r ** 2) / s)
        if sp.degree(s, x) == 0:
            return p1, q1
        a = sp.quo(sp.expand(r + fl), s, x)
        p0, p1 = p1, sp.expand(a * p1 + p0)
        q0, q1 = q1, sp.expand(a * q1 + q0)
    return None


def certify_pell(P, B):
    """Residues only at infinity: u = a + b*y from the continued fraction of sqrt(P); c from the
    residue at infinity (linear in c); w by stage 2a's producer."""
    if not sp.sqrt(sp.Poly(P, x).LC()).is_Rational:
        return None, None, "pell: lc not a square (an irrational residue at infinity)"
    res = pell(P)
    if res is None:
        return None, None, "pell: no unit"
    a, b = res
    g = g_of(a, b, P)
    def rinf(X):
        cX = sp.cancel(X * P)
        h = H.hermite(cX, P)
        if h is None:
            return None
        cr = H.cr_of(X, P, h)
        if sp.fraction(cr)[1].free_symbols:
            return None
        return H.res_inf_q(P, cr)
    rB, rg = rinf(B), rinf(g)
    if rB is None or rg in (None, 0):
        return None, None, "pell: residue"
    cand = sp.Rational(rB) / sp.Rational(rg)
    Bres = sp.cancel(B - cand * g)
    hh = H.hermite(sp.cancel(Bres * P), P)
    if hh is None:
        return None, None, "pell: hermite"
    crr = H.cr_of(Bres, P, hh)
    if sp.fraction(crr)[1].free_symbols or H.res_inf_q(P, crr) != 0:
        return None, None, "pell: remainder has residues"
    kind, wb = H.lin_witness(P, crr)
    if kind != "sol":
        return "notElementary", (0, [(cand, a, b)], (hh, wb)), "pell, remainder incons"
    w = sp.cancel(hh + wb)
    w0 = sp.diff(P, x) / (2 * P)
    if sp.cancel(sp.diff(w, x) + w * w0 + cand * g - B) != 0:
        return None, None, "pell: check"
    return "integral", (w, [(cand, a, b)]), "pell"



# ---------------------------------------------------------------------------------------------
# An independent re-check (SymPy), and Lean text
# ---------------------------------------------------------------------------------------------

def log_odd(P, a, b):
    """Lean's logOdd, in SymPy."""
    w0 = sp.diff(P, x) / (2 * P)
    N = sp.expand(a ** 2 - b ** 2 * P)
    if N == 0:
        return sp.Integer(0)
    return sp.cancel(2 * (a * (sp.diff(b, x) + b * w0) - sp.diff(a, x) * b) / N)


def check_identity(P, B, w, logs):
    """Lean's checkLog, in SymPy."""
    w0 = sp.diff(P, x) / (2 * P)
    return sp.cancel(B - (sp.diff(w, x) + w * w0 + sum(c * log_odd(P, a, b) for c, a, b in logs))) == 0


def remainder(P, B, w, logs):
    """Lean's remInput's B, in SymPy."""
    w0 = sp.diff(P, x) / (2 * P)
    return sp.cancel(B - (sp.diff(w, x) + w * w0) - sum(c * log_odd(P, a, b) for c, a, b in logs))


def bezout(P):
    s, t, g = sp.gcdex(sp.Poly(P, x), sp.Poly(sp.diff(P, x), x))
    if g.as_expr() != 1:
        raise H.Refuse("producer: P not squarefree")
    return s.as_expr(), t.as_expr()


def lean_logcert(P, cert) -> str:
    s, t = bezout(P)
    w, logs = cert[0], cert[1]
    terms = ", ".join(f"⟨{H.lean_q(H.Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)))}, "
                      f"{H.lean_lvl(a)}, {H.lean_lvl(b)}⟩" for c, a, b in logs)
    return f"⟨{H.lean_lvl(s)}, {H.lean_lvl(t)}, {H.lean_lvl(w)}, [{terms}]⟩"


def lean_remcert(P, cert) -> str:
    """Stage 2a's certificate for the remainder (notElementaryLog)."""
    s, t = bezout(P)
    h, lam = cert[2]
    return H.lean_cert(H.Cert(s, t, h, ("incons", lam)))


LEAN_HEADER = """import Risch

/-! Generated by scripts/run_hypcorpus.py (ADR 0013 S3); do not edit by hand. -/

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def bkind {inp : HypInput} : HypBResult inp → String
  | .stage2a (.integral ..) => "integral"
  | .stage2a (.notElementary ..) => "notElementary"
  | .stage2a (.refused r) => s!"stage2a refused {repr r}"
  | .integralLog .. => "integralLog"
  | .notElementaryLog .. => "notElementaryLog"
  | .refused r rl => s!"refused {repr r}/{repr rl}"

def brun (inp : HypInput) (cA : Option HypCert) (cL : HypLogCert) : String :=
  bkind (rischHypB (fun _ => cA) (fun _ => some cL) inp)
"""


def selftest():
    """Honest cases, both special entries, a multi-step Pell unit; negative controls (rule 9):
    an irrational-residue entry gets nothing, and perturbed certificates fail the re-check."""
    bad = 0
    def check(name, cond):
        nonlocal bad
        print(("ok   " if cond else "FAIL ") + name)
        bad += not cond
    honest = ["1/(x*sqrt(x**3+1))", "x/sqrt(x**4+1)", "x*sqrt(x**4-2)", "1/(x*sqrt(x**4+1))",
              "x*(3*x**2+2)*sqrt(x**4+5)", "x**19/sqrt(x**8+1)", "2*sqrt(x**4+x)/(x**3+1)",
              "(2 + 2*x - x**2)/((2 + x**2)*sqrt(x**3 - 1))"]
    for t in honest:
        pr = H.translate(H.g0.parse(t))
        k, cert, why = certify(pr.P, pr.B)
        ok = k == "integral" and check_identity(pr.P, pr.B, cert[0], cert[1])
        check(f"integral {t} ({why})", ok)
        if ok:
            c, a, b = cert[1][0]
            check(f"  negative: c doubled rejected ({t})",
                  not check_identity(pr.P, pr.B, cert[0], [(2 * c, a, b)] + cert[1][1:]))
            check(f"  negative: the other branch rejected ({t})",
                  not check_identity(pr.P, pr.B, cert[0], [(c, a, -b)] + cert[1][1:]))
    for t in ["x/((2-x)*sqrt(x**3+1))", "x/((x+2)*sqrt(1-x**3))"]:
        pr = H.translate(H.g0.parse(t))
        k, cert, why = certify(pr.P, pr.B)
        ok = k == "notElementary"
        if ok:
            rem = remainder(pr.P, pr.B, cert[0], cert[1])
            ok = not check_identity(pr.P, pr.B, cert[0], cert[1]) and \
                not sp.fraction(sp.cancel(H.cr_of(rem, pr.P, cert[2][0])))[1].free_symbols
        check(f"notElementary {t} ({why})", ok)
    for t in ["1/((x**2+2)*sqrt(x**3+1))", "x*sqrt(2*x**4+3)"]:
        pr = H.translate(H.g0.parse(t))
        k, cert, why = certify(pr.P, pr.B)
        check(f"negative: no certificate for {t} ({why})", k is None)
    return bad


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(1 if selftest() else 0)
    print(__doc__)
