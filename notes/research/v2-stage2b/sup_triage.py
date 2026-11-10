"""Untrusted planning triage (lead, 2026-11-10): Rubi's algebraic-file entries whose curve is
neither genus 0 nor y^2 = P.

Usage: ~/venvs/risch/bin/python -I sup_triage.py ROOT [--selftest] [--json OUT]

Classification of every parameter-free algebraic entry (only x):
* single radical: every fractional power's base is c_j * T^{m_j} for one rational function T
  (c_j rational with c_j^{p_j/q_j} rational); then the field is Q(x)(y), y^N = T', N reduced
  by the exponents used and by gcd with T's multiplicities; genus by Riemann-Hurwitz,
  g = 1 - N + 1/2 * sum_P (N - gcd(N, e_P)) over the zeros/poles of T' and infinity.
  N = 2: quadratic (ADRs 0009-0011's classes); genus 0: G0-Q's class (ADR 0009, any N);
  N >= 3 and g >= 1: **superelliptic**.
* otherwise **general**: several radical fields, nested radicals, or constants needing a number
  field.
Residues (superelliptic only): the integrand is reduced to sum_k a_k(x) y^k mod y^N - T'; the
residue of f dx at every place over the poles of the a_k, the zeros/poles of T', and infinity,
by numerical contour integration on the Riemann surface (y continued along the loop, each place
followed for its ramification index; mpmath, 30 digits). A residue r != 0 is "rational" if r is
rational, "cyclotomic" if r / zeta^j is rational for some N-th root of unity zeta^j (so Q(zeta_N)
suffices), else "larger". A triage, not a proof; Rubi's kind as in scripts/run_hypcorpus.py.
"""
import json, sys
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import mpmath as mp
import sympy as sp

ROOT = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ROOT / "scripts"))
from make_expcorpus import ELEMENTARY, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

x, Y = sp.Symbol("x"), sp.Symbol("Y")
mp.mp.dps = 30


class Out(Exception):
    pass


def power_root(B):
    """(c, U, m): B = c * U^m with m maximal, U monic-ish (content 1)."""
    num, den = sp.fraction(sp.cancel(B))
    fn, fd = sp.factor_list(num, x), sp.factor_list(den, x)
    exps = [e for _, e in fn[1]] + [e for _, e in fd[1]]
    if not exps:
        return sp.Rational(fn[0], fd[0]), sp.Integer(1), 0
    m = 0
    for e in exps:
        m = gcd(m, e)
    U = sp.Mul(*[q ** (e // m) for q, e in fn[1]]) / sp.Mul(*[q ** (e // m) for q, e in fd[1]])
    c = sp.Rational(fn[0]) / sp.Rational(fd[0])
    if c < 0 and m % 2 == 1:            # the sign belongs to U: B = (-c) * (-U)^m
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
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        raise Out("not algebraic")
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows:
        raise Out("rational")
    for p in pows:
        if any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)):
            raise Out("general: nested radical")
    T = None
    data = []
    for p in pows:
        c, U, m = power_root(p.base)
        if m == 0:
            raise Out("general: constant radicand")
        if T is None:
            T = U
        elif sp.cancel(U - T) != 0:
            if sp.cancel(U + T) == 0:
                c, U = c * (-1) ** m, T
            else:
                r = sp.cancel(U / T)
                if r.is_constant() or sp.cancel(T / U).is_constant():
                    raise Out("general: radicands differ by a constant")
                raise Out("general: several radical fields")
        data.append((p, c, m * p.exp))
    out = []
    for p, c, a in data:
        cr = rat_root(c, (a / 1).p if False else p.exp.p, p.exp.q)
        if cr is None:
            raise Out("general: constant radicand (number field)")
        out.append((p, cr, a))              # p = cr * T^a
    data = out
    n = 1
    for _, _, a in data:
        n = n * a.q // gcd(n, a.q)
    ks = [int(a * n) for _, _, a in data]
    h = 0
    for k in ks:
        h = gcd(h, k)
    h = gcd(h, n)
    N0 = n // h                               # field Q(x)(T^(1/N0))
    num, den = sp.fraction(sp.cancel(T))
    fac = [(q, e) for q, e in sp.factor_list(num, x)[1]] + [(q, -e) for q, e in sp.factor_list(den, x)[1]]
    g0 = N0
    for _, e in fac:
        g0 = gcd(g0, abs(e))
    N = N0 // g0
    Tp = sp.cancel(sp.Mul(*[q ** (e // g0) for q, e in fac]))   # y^N = Tp (y = T^(1/N0) up to a power)
    # substitution: p = cr * T^(m e) = cr * Tp^(g0 m e) ; with y = Tp^(1/N): Tp^(K/N), K = g0 m e N
    sub = {}
    for p, cr, a in data:
        K = a * g0 * N
        if not K.is_Integer:
            raise Out("general: exponent bookkeeping")
        K = int(K)
        sub[p] = cr * Tp ** (K // N) * Y ** (K % N)
    pts = [(int(sp.degree(q, x)), e // g0) for q, e in fac]
    einf = -(int(sp.degree(sp.fraction(Tp)[0], x)) - int(sp.degree(sp.fraction(Tp)[1], x)))
    s = sum(d * (N - gcd(N, abs(e))) for d, e in pts) + (N - gcd(N, abs(einf)))
    genus = 1 - N + sp.Rational(s, 2)
    return dict(N=N, T=Tp, genus=int(genus), sub=sub)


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


def roots_of(expr):
    q = sp.Poly(expr, x)
    if q.degree() <= 0:
        return []
    return [mp.mpc(complex(z)) for z in q.sqf_part().nroots(n=30, maxsteps=500)]


def loop_residue(F, Tf, N, center, rad, y0, orient=1, M=256):
    """(1/2pi i) * loop integral of F(x, y) dx around center, y^N = Tf(x), y continued from y0,
    repeated until y returns to y0; returns (residue, number of loops)."""
    tot, y, loops = mp.mpc(0), y0, 0
    while True:
        loops += 1
        for j in range(M):
            th = orient * 2 * mp.pi * (j + mp.mpf(1) / 2) / M
            xx = center + rad * mp.expj(th)
            # continue y: the N-th root of Tf(xx) nearest to y
            base = mp.root(Tf(xx), N)
            cands = [base * mp.expj(2 * mp.pi * k / N) for k in range(N)]
            y = min(cands, key=lambda c: abs(c - y))
            dx = orient * 1j * rad * mp.expj(th) * 2 * mp.pi / M
            tot += F(xx, y) * dx
        if abs(y - y0) < 1e-8 * max(1, abs(y0)) or loops >= N:
            break
    return tot / (2j * mp.pi), loops


def kind_of(r, N):
    if abs(r) < mp.mpf(10) ** -15:
        return "zero"
    for j in range(N):
        z = r / mp.expj(2 * mp.pi * j / N)
        if abs(mp.im(z)) < 1e-15 * max(1, abs(z)):
            q = Fraction(float(mp.re(z))).limit_denominator(10 ** 6)
            if abs(mp.re(z) - mp.mpf(q.numerator) / q.denominator) < 1e-15 * max(1, abs(z)):
                return "rational" if j == 0 else "cyclotomic"
    return "larger"


def residues(f, info):
    N, T = info["N"], info["T"]
    a = reduce_f(f, info)
    Ff = sp.lambdify((x, Y), sum(a[k] * Y ** k for k in range(1, N)), "mpmath")   # the non-rational part
    Tf = sp.lambdify(x, T, "mpmath")
    tn, td = sp.fraction(T)
    cand = set()
    for k in range(1, N):
        if a[k] != 0:
            cand |= {complex(z) for z in roots_of(sp.fraction(a[k])[1])}
    cand |= {complex(z) for z in roots_of(tn)} | {complex(z) for z in roots_of(td)}
    cand = [mp.mpc(z) for z in cand]
    out = []
    pts = cand
    for z in pts:
        others = [abs(z - w) for w in pts if w != z]
        rad = (min(others) / 4) if others else mp.mpf(1) / 4
        rad = min(rad, mp.mpf(1) / 4)
        seen = []
        for k in range(N):
            xs = z + rad
            y0 = mp.root(Tf(xs), N) * mp.expj(2 * mp.pi * k / N)
            if any(abs(y0 - s) < 1e-8 for s in seen):
                continue
            r, loops = loop_residue(Ff, Tf, N, z, rad, y0)
            # mark the branches visited by this place
            seen.append(y0)
            for j in range(1, loops):
                seen.append(y0 * mp.expj(2 * mp.pi * 0))
            out.append(("fin", r, loops))
    big = 4 * max([abs(z) for z in pts] + [mp.mpf(1)])
    for k in range(N):
        y0 = mp.root(Tf(big), N) * mp.expj(2 * mp.pi * k / N)
        r, loops = loop_residue(Ff, Tf, N, mp.mpc(0), big, y0, orient=-1)
        out.append(("inf", r, loops))
    return out


def summarize(res, N):
    kinds = Counter()
    for where, r, _ in res:
        k = kind_of(r, N)
        if k != "zero":
            kinds[k] += 1
    if not kinds:
        return "residue-free"
    if set(kinds) <= {"rational"}:
        return "rational"
    if set(kinds) <= {"rational", "cyclotomic"}:
        return "Q(zeta_N)"
    return "larger"


def entries():
    for path in sorted((ROOT / "sources" / "rubi-algebraic").glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            try:
                f, F = parse_mathematica(p[0]), parse_mathematica(p[3])
            except Exception:  # noqa: BLE001
                continue
            if f.free_symbols != {x}:
                continue
            yield path.name, lineno, p[0], f, F


def selftest():
    bad = 0
    def chk(name, got, want):
        nonlocal bad
        print(("ok   " if got == want else "FAIL ") + f"{name}: {got} (want {want})")
        bad += got != want
    for s, want in [("1/(x**3+1)**(1/3)", ("superelliptic", 1)), ("(x**3+1)**(1/3)", ("superelliptic", 1)),
                    ("1/(x*(x+1)**2)**(1/3)", ("genus0", 0)), ("1/(x**2+1)**(1/3)", ("superelliptic", 1)), ("x**(1/3)", ("genus0", 0)),
                    ("1/sqrt(x**3+1)", ("quadratic", 1)), ("(x**4+1)**(1/4)", ("superelliptic", 3)),
                    ("sqrt(x)*sqrt(x+1)", ("out", None)), ("(1-x)**(1/4)/(1+x)", ("genus0", 0)), ("(1-x**3)**(1/3)", ("superelliptic", 1)), ("1/((x**3+1)**(2/3))", ("superelliptic", 1))]:
        try:
            i = classify(sp.sympify(s))
            got = ("quadratic" if i["N"] == 2 else "genus0" if i["genus"] == 0 else "superelliptic", i["genus"])
        except Out:
            got = ("out", None)
        chk("class " + s, got, want)
    # residues: d/dx log(y - 1)-type integrands; a known residue-free one; a known residue
    for s, want in [("1/(x**3+1)**(2/3)", "residue-free"),     # dx/y^2 on y^3 = x^3 + 1
                    ("x**2/(x**3+1)**(2/3)", "residue-free"),  # (y)' up to 1: exact
                    ("1/(x*(x**3+1)**(1/3))", "Q(zeta_N)"),    # residues zeta^j at the 3 places over 0
                    ("x**2/(x**3+2)**(1/3)/(x**3+1)", "Q(zeta_N)"),  # y(alpha)^3 = 1: residues zeta^j/3
                    ("x**2/(x**3+3)**(1/3)/(x**3+1)", "larger")]:  # y(alpha)^3 = 2: 2^(-1/3) zeta^j/3
        f = sp.sympify(s); i = classify(f)
        chk("residues " + s, summarize(residues(f, i), i["N"]), want)
    return bad


def main():
    if "--selftest" in sys.argv:
        return 1 if selftest() else 0
    rows, cnt = [], Counter()
    for fname, line, text, f, F in entries():
        funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
        rubi = "special" if funcs - ELEMENTARY else "elementary"
        row = dict(file=fname, line=line, mathematica=text, rubi=rubi)
        try:
            info = classify(f)
            cls = "quadratic" if info["N"] == 2 else ("genus 0 (G0-Q)" if info["genus"] == 0 else "superelliptic")
            row.update(cls=cls, N=info["N"], genus=info["genus"], T=str(info["T"]))
            if cls == "superelliptic":
                import signal
                def al(*_):
                    raise TimeoutError
                signal.signal(signal.SIGALRM, al); signal.alarm(180)
                try:
                    row["res"] = summarize(residues(f, info), info["N"])
                except TimeoutError:
                    row["res"] = "timeout 180 s"
                except Exception as ex:  # noqa: BLE001
                    row["res"] = "error " + type(ex).__name__
                signal.alarm(0)
        except Out as o:
            row["cls"] = str(o)
        except Exception as ex:  # noqa: BLE001
            row["cls"] = "error " + type(ex).__name__
        cnt[(row["cls"], rubi)] += 1
        rows.append(row)
        print(json.dumps(row), flush=True)
    if "--json" in sys.argv:
        Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(rows, indent=1))
    for k, v in sorted(cnt.items(), key=str):
        print(f"{v:5d} {k}", file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main())
