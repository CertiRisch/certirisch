"""Untrusted producer prototype for the superelliptic scoping note
(notes/research/superelliptic-scope.md; lead, 2026-11-10). No Lean; a planning tool.

Usage: ~/venvs/risch/bin/python -I superelliptic-proto.py ROOT TRIAGE_JSON [--selftest] [--json OUT]

ROOT is the repo; TRIAGE_JSON is sup_triage.py's --json output (its "superelliptic" rows are
re-classified here with sup_triage.classify, the same code).

Per entry (y^N = T after normalization, T in Q[x]):
  1. normalize: y = y' * prod q^floor(e_q/N) so that T' = c * prod q^(e_q mod N) is a polynomial;
     the stage is scoped to T' squarefree (every e_q mod N in {0, 1});
  2. split f = sum_k a_k(x) y^k (the eigencomponents of y -> zeta*y); k = 0 is rational;
  3. for each k >= 1 with a_k != 0:
       Hermite: h_k with r_k = a_k - h_k' - (k/N)(T'/T) h_k and c_k = r_k * T a polynomial
       (none: a finite residue in component k);
       infinity: if N | k*deg T, rho_k (the residue at infinity up to zeta^(jk) lc^(k/N)) from
       the binomial series (1 + e)^(k/N), else 0 by ramification;
       the system  N T b' + k T' b = N c_k,  deg b <= deg c_k + 1 - deg T:
       a solution b -> component integral ((h_k + b) y^k); an inconsistency vector -> component
       not elementary.
  4. the entry: "integral" if every nonzero component is integral; "notElementary" if some
     component is residue-free and refuted (the analogue of H4: each component of an elementary
     integrand is elementary); otherwise "refused" (with the first component's reason).
Independent checks: the integral answers are differentiated back (SymPy, exact); a generous ansatz
(b = q / den(a_k)^2, deg q large) with no Hermite step and no H6 bound must agree; Chebyshev's
theorem on binomial differentials x^m (a + b x^n)^p where the entry has that shape.
"""
import json, sys
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

import sympy as sp

ROOT = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ROOT / "notes" / "research" / "v2-stage2b"))
import sup_triage as ST  # noqa: E402  (reads sys.argv[1] as ROOT too)

x, Y = ST.x, ST.Y


class Refuse(Exception):
    pass


def normalize(info, a):
    """(Tn, a'): y = y' * W with W = prod q^floor(e/N); Tn = T / W^N a polynomial; a'_k = a_k W^k."""
    N, T = info["N"], sp.cancel(info["T"])
    num, den = sp.fraction(T)
    cn, fn = sp.factor_list(num, x)
    cd, fd = sp.factor_list(den, x)
    fac = [(q, e) for q, e in fn] + [(q, -e) for q, e in fd]
    W = sp.Integer(1)
    Tn = sp.Rational(cn) / sp.Rational(cd)
    for q, e in fac:
        W *= q ** (e // N)
        Tn *= q ** (e % N)
    Tn = sp.expand(Tn)
    sqf = all(e % N in (0, 1) for _, e in fac)
    return Tn, [sp.cancel(a[k] * W ** k) for k in range(N)], sqf


def hermite(a, T, N, k):
    """h with (a - h' - (k/N) T'/T h) * T a polynomial; None if none exists."""
    num, den = sp.fraction(sp.cancel(a))
    E = sp.expand(den)
    if sp.degree(E, x) <= 0:
        return sp.Integer(0)
    deg_n = int(max(sp.degree(num, x), 0) + sp.degree(den, x) + sp.degree(T, x) + 2)
    cs = sp.symbols(f"n0:{deg_n + 1}")
    h = sum(ci * x ** i for i, ci in enumerate(cs)) / E
    r = sp.together((a - sp.diff(h, x) - sp.Rational(k, N) * sp.diff(T, x) / T * h) * T)
    Nn, D = sp.fraction(r)
    rem = sp.Poly(sp.rem(sp.expand(Nn), sp.expand(D), x), x)
    sol = sp.solve(rem.coeffs(), cs, dict=True)
    if not sol:
        return None
    s = {ci: sol[0].get(ci, 0) for ci in cs}
    return sp.cancel(h.subs(s).subs({ci: 0 for ci in cs}))


def rho_inf(c, T, N, k):
    """The residue of (c/T) y^k dx at the places over infinity, up to the factor -zeta^(jk) lc^(k/N)
    (the j-th place); 0 when N does not divide k deg T (then it vanishes by ramification)."""
    d = int(sp.degree(T, x))
    if (k * d) % N != 0 or c == 0:
        return sp.Integer(0)
    lc = sp.Poly(T, x).LC()
    u = sp.Symbol("u")
    # x = 1/u: (c/T) y^k dx = c(1/u) T(1/u)^(k/N - 1) (-du/u^2), T(1/u) = lc u^-d (1 + e(u))
    e = sp.expand(sp.cancel(u ** d * T.subs(x, 1 / u) / lc - 1))
    nmax = int(sp.degree(c, x)) + d + 4
    ser = sp.series((1 + e) ** (sp.Rational(k, N) - 1), u, 0, nmax).removeO()
    # c_i u^-i * lc^.. u^(-d(k/N - 1)) * ser * (-u^-2): the u^-1 term needs ser's u^need,
    # need = i + d(k/N - 1) + 1 (overall sign and lc^(k/N - 1) dropped: only zero/nonzero matters)
    cp = sp.Poly(c, x)
    tot = 0
    for i in range(cp.degree() + 1):
        need = i + d * (sp.Rational(k, N) - 1) + 1
        if need >= 0 and sp.Integer(need) == need:
            tot += cp.coeff_monomial(x ** i) * ser.coeff(u, int(need))
    return sp.nsimplify(tot)


def lin(c, T, N, k):
    """('sol', b) or ('incons', λ) for N T b' + k T' b = N c, deg b <= deg c + 1 - deg T."""
    d = int(sp.degree(T, x))
    if c == 0:
        return "sol", sp.Integer(0), -1
    dc = int(sp.degree(c, x))
    M = dc + 1 - d
    if M >= 0:
        bs = sp.symbols(f"b0:{M + 1}")
        b = sum(bi * x ** i for i, bi in enumerate(bs))
        eq = sp.Poly(sp.expand(N * T * sp.diff(b, x) + k * sp.diff(T, x) * b - N * c), x)
        sol = sp.solve(eq.coeffs(), bs, dict=True)
        if sol:
            return "sol", sp.expand(b.subs(sol[0]).subs({bi: 0 for bi in bs})), M
    return "incons", None, M


def generous(a, T, N, k):
    """Independent: is a y^k = (b y^k)' for some b = q/den(a)^2, deg q <= deg den(a)^2 + deg a + 6?"""
    num, den = sp.fraction(sp.cancel(a))
    E = sp.expand(den ** 2)
    m = int(sp.degree(E, x) + max(sp.degree(num, x), 0) + 6)
    qs = sp.symbols(f"q0:{m + 1}")
    b = sum(qi * x ** i for i, qi in enumerate(qs)) / E
    r = sp.together(sp.diff(b, x) + sp.Rational(k, N) * sp.diff(T, x) / T * b - a)
    eq = sp.Poly(sp.expand(sp.fraction(r)[0]), x)
    return bool(sp.solve(eq.coeffs(), qs, dict=True))


def chebyshev(f):
    """For f = C x^m (a + b x^n)^p (m, n, p rational, a b != 0): elementary iff p, (m+1)/n or
    (m+1)/n + p is an integer. None if f is not of that shape."""
    f = sp.powsimp(sp.factor(f))
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if len({p.base for p in pows}) != 1:
        return None
    base = pows[0].base
    bp = sp.Poly(base, x)
    terms = bp.terms()
    if len(terms) != 2 or min(t[0][0] for t in terms) != 0:
        return None
    n = max(t[0][0] for t in terms)
    rest = sp.powsimp(sp.cancel(f / base ** pows[0].exp))
    # rest must be C x^m (allowing integer powers of base folded in)
    m_ = None
    for j in range(-12, 13):
        r2 = sp.cancel(rest / base ** j)
        if sp.Poly(sp.fraction(r2)[0], x).is_monomial and sp.Poly(sp.fraction(r2)[1], x).is_monomial:
            nn, dd = sp.fraction(r2)
            m_ = sp.degree(nn, x) - sp.degree(dd, x)
            p_ = pows[0].exp + j
            break
    if m_ is None:
        return None
    m_, n, p_ = sp.Rational(m_), sp.Rational(n), sp.Rational(p_)
    return p_.is_integer or ((m_ + 1) / n).is_integer or ((m_ + 1) / n + p_).is_integer


def run(f, info):
    a = ST.reduce_f(f, info)
    N = info["N"]
    T, a, sqf = normalize(info, a)
    if not sqf:
        raise Refuse("T not squarefree after normalization")
    comps, res = {}, []
    for k in range(1, N):
        if a[k] == 0:
            continue
        h = hermite(a[k], T, N, k)
        if h is None:
            comps[k] = ("finite residue", None)
            continue
        c = sp.cancel((a[k] - sp.diff(h, x) - sp.Rational(k, N) * sp.diff(T, x) / T * h) * T)
        rho = rho_inf(c, T, N, k)
        if rho != 0:
            comps[k] = ("residue at infinity", rho)
            continue
        kind, b, M = lin(c, T, N, k)
        if kind == "sol":
            v = sp.cancel(h + b)
            chk = sp.cancel(sp.diff(v, x) + sp.Rational(k, N) * sp.diff(T, x) / T * v - a[k])
            if chk != 0:
                raise Refuse("producer bug: integral answer does not differentiate back")
            comps[k] = ("integral", v)
        else:
            comps[k] = ("notElementary", M)
        gen = generous(a[k], T, N, k)
        if gen != (kind == "sol"):
            raise Refuse(f"generous ansatz disagrees on component {k}")
    kinds = [v[0] for v in comps.values()]
    if not kinds:
        ans = "integral"                         # rational integrand (k = 0 only)
    elif all(k == "integral" for k in kinds):
        ans = "integral"
    elif "notElementary" in kinds:
        ans = "notElementary"
    else:
        ans = "refused: " + next(k for k in kinds if k != "integral")
    return ans, T, comps, a


def selftest():
    bad = 0
    def chk(name, got, want):
        nonlocal bad
        print(("ok   " if got == want else "FAIL ") + f"{name}: {got} (want {want})")
        bad += got != want
    cases = [("1/(x**3+1)**(1/3)", "refused: residue at infinity"),   # elementary (Chebyshev), logs at infinity
             ("x**2/(x**3+1)**(2/3)", "integral"),          # (y)' = x^2/y^2
             ("1/(x**3+1)**(2/3)", "notElementary"),
             ("1/(x*(x**3+1)**(1/3))", "refused: finite residue"),
             ("x/(x**4+1)**(1/2)/(x**4+1)**(1/4)", "notElementary"),
             ("(x**3+1)**(1/3)", "notElementary"),
             ("x**2*(x**3+1)**(1/3)", "integral"),          # (x^3+1)^(4/3)/4
             ("x/(x**4+1)**(1/2)", None),                   # N = 2: not this stage
             ("x**3/(x**4+1)**(1/2)", None),
             ("x/(1+x**2)**(1/4)", "integral"),            # genus 0 curve, still fine
             ("1/(2+3*x**2)**(1/4)", "notElementary"),     # Chebyshev: not elementary
             ("x*(2+3*x**2)**(-1/4)", "integral"),
             ("x**3/(x**4+1)**(1/3)*(1/(x**4+1))", "integral"),
             ]
    for s, want in cases:
        f = sp.sympify(s)
        try:
            info = ST.classify(f)
            if info["N"] < 3:
                got = None
            else:
                got = run(f, info)[0]
        except ST.Out:
            got = None
        chk(s, got, want)
    # rho at infinity: on y^4 = x^2 + 1 the component k = 2 (y^2 = sqrt(x^2+1)) of x dx/(x^2+1)^(1/2)
    # has c/T y^2 with c = x: residue of x dx / sqrt(x^2 + 1) at infinity: 0 (antiderivative sqrt)
    chk("rho x/sqrt(x^2+1) as k=2, N=4", rho_inf(x, x ** 2 + 1, 4, 2), 0)
    chk("rho 1/sqrt(x^2+1) as k=2, N=4", rho_inf(sp.Integer(1), x ** 2 + 1, 4, 2) != 0, True)   # asinh
    chk("rho x^2/sqrt(x^4+1) (k=1,N=2)", rho_inf(x ** 2, x ** 4 + 1, 2, 1), 0)
    chk("rho x/sqrt(x^4+1) (k=1,N=2)", rho_inf(x, x ** 4 + 1, 2, 1) != 0, True)            # asinh(x^2)/2
    chk("rho k d not divisible", rho_inf(x ** 5, 3 * x ** 2 + 2, 3, 1), 0)
    chk("chebyshev 1/(1+x^3)^(1/3)", chebyshev(sp.sympify("1/(1+x**3)**(1/3)")), True)
    chk("chebyshev (1+x^3)^(1/3)", chebyshev(sp.sympify("(1+x**3)**(1/3)")), False)
    chk("rho 1 as k=2 on y^3 = x^3+1", rho_inf(sp.Integer(1), x ** 3 + 1, 3, 2) != 0, True)
    chk("rho 1 as k=1 on y^3 = x^3+1", rho_inf(sp.Integer(1), x ** 3 + 1, 3, 1), 0)
    chk("chebyshev 1/(2+3x^2)^(1/4)", chebyshev(sp.sympify("1/(2+3*x**2)**(1/4)")), False)
    chk("chebyshev x/(2+3x^2)^(1/4)", chebyshev(sp.sympify("x/(2+3*x**2)**(1/4)")), True)
    return bad


def main():
    if "--selftest" in sys.argv:
        return 1 if selftest() else 0
    rows = json.load(open(sys.argv[2]))
    want = {(r["file"], r["line"]): r for r in rows if r.get("cls") == "superelliptic"}
    out, cnt = [], Counter()
    for fname, line, text, f, F in ST.entries():
        r = want.get((fname, line))
        if r is None:
            continue
        info = ST.classify(f)
        row = dict(file=fname, line=line, mathematica=text, rubi=r["rubi"], triage=r["res"],
                   N=info["N"], genus=r["genus"])
        rubi_log = bool(F.atoms(sp.log) or F.find(lambda e: e.is_Function and
                        e.func.__name__ in ("atan", "atanh", "acoth", "acot", "asinh", "acosh")))
        row["rubi_log"] = rubi_log
        try:
            ans, T, comps, a = run(f, info)
            row.update(answer=ans, T=str(T), comps={k: v[0] for k, v in comps.items()})
            nk = [k for k in range(1, info["N"]) if a[k] != 0]
            row["ks"] = nk
            try:
                row["chebyshev"] = chebyshev(f)
            except Exception:  # noqa: BLE001  (a cross-check only; not the answer)
                row["chebyshev"] = "n/a"
        except Refuse as ex:
            row.update(answer="refused: " + str(ex))
        except Exception as ex:  # noqa: BLE001
            row.update(answer="error " + type(ex).__name__ + " " + str(ex)[:80])
        out.append(row)
        cnt[(r["res"], r["rubi"], row["answer"])] += 1
        print(json.dumps(row, default=str), flush=True)
    if "--json" in sys.argv:
        Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(out, indent=1, default=str))
    for k, v in sorted(cnt.items(), key=str):
        print(f"{v:5d} {k}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
