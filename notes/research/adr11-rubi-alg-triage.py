"""Untrusted triage of Rubi's algebraic-function test files for ADR 0011 (stage 2a).

Usage: ~/venvs/risch/bin/python -I notes/research/adr11-rubi-alg-triage.py RUBI_ALG_DIR [--json OUT]

RUBI_ALG_DIR holds the 40 files of "1 Algebraic functions" of Rubi's test suite (MIT licence;
committed under sources/rubi-algebraic/, SOURCES.md). The files are untrusted data: parsed with
sympy.parsing.mathematica, never run.

For every entry whose integrand has no parameter (only x), as in scripts/make_expcorpus.py:
* algebraic: no function other than +, *, ^ (rational exponents);
* one quadratic radical field: every fractional power has exponent denominator 2 and its base is
  r^2 * S for one rational function S (the same S for all); then y^2 = P with P the squarefree
  part of num(S) * den(S), d = deg P, genus ceil(d/2) - 1 (genus 0 when d <= 2);
* for genus >= 1: f = A + C/y with A, C in Q(x) (reduction mod y^2 - P), and the residues of
  C/y dx at the places where they can be nonzero (unramified poles of C, and infinity when d is
  even; at branch points and at a ramified infinity they vanish by parity in the local
  parameter). Residues are computed numerically (mpmath contour integrals, 50 digits): a
  triage, not a proof.
* Rubi's answer: elementary, or uses a special function (EllipticF, ...): presumed notElementary.

Negative controls (--selftest): integrands with a known residue (1/(x*sqrt(x^3+1))) must be
classified "residues", residue-free ones (1/sqrt(x^3+1), the derivative of sqrt(x^3+1)) "residue-free",
a genus-0 radicand genus 0, two different radical fields "several fields", and exp(x) "not algebraic".
"""

import json
import sys
from collections import Counter
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from make_expcorpus import ELEMENTARY, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

x = sp.Symbol("x")
Y = sp.Symbol("Y")
mp.mp.dps = 50


class Out(Exception):
    pass


def nroots(poly, var):
    """Numerical roots of the squarefree part of poly, without the root 0 when var is u."""
    q = sp.Poly(poly, var)
    if q.degree() <= 0:
        return []
    q = q.sqf_part()
    while q.degree() > 0 and q.eval(0) == 0 and var.name == "u":
        q = sp.Poly(sp.quo(q.as_expr(), var), var)
    if q.degree() <= 0:
        return []
    return [complex(r) for r in q.nroots(n=30, maxsteps=500)]


def classify(f):
    """(class, data) for an integrand f in x."""
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        raise Out("not algebraic")
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows:
        raise Out("rational")
    S = None
    for p in pows:
        if any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)):
            raise Out("nested radical")
        if not (p.exp.is_Rational and p.exp.q == 2):
            raise Out("radical of index != 2")
        num, den = sp.fraction(sp.cancel(p.base))
        sf = sp.sqf_list(sp.Poly(num * den, x))
        part = sf[0].sign() if hasattr(sf[0], "sign") else sp.sign(sf[0])
        Pp = sp.Integer(sf[0]) / abs(sp.Integer(sf[0]))
        for fac, mult in sf[1]:
            if mult % 2:
                Pp *= fac.as_expr()
        Pp = sp.expand(Pp)
        if S is None:
            S = Pp
        elif sp.simplify(S / Pp).is_constant() and sp.sqrt(sp.simplify(S / Pp)).is_rational:
            pass
        elif sp.cancel(S - Pp) != 0:
            raise Out("several radical fields")
    if S.is_constant():
        raise Out("constant radicand (number field)")
    d = sp.degree(S, x)
    if d <= 2:
        return "genus 0", dict(P=str(S), d=int(d))
    return "genus>=1", dict(P=S, d=int(d))


def split_AC(f, P):
    """f = A + C/y in Q(x)(y), y^2 = P: replace each base^(k/2) by r^k * Y^k (r^2 = base/P)."""
    reps = {}
    for p in f.atoms(sp.Pow):
        if p.exp.is_Rational and p.exp.q == 2:
            r2 = sp.cancel(p.base / P)
            r = sp.sqrt(r2)
            r = sp.cancel(sp.powsimp(sp.factor(r), force=True))
            if not sp.cancel(r ** 2 - r2) == 0 or r.has(sp.Pow) and any(
                    q.exp.is_Rational and q.exp.q != 1 for q in r.atoms(sp.Pow)):
                raise Out("radical base not r^2 * P with r rational")
            reps[p] = (r * Y) ** (2 * p.exp)
    g = sp.expand(f.xreplace(reps))
    num, den = sp.fraction(sp.together(g))
    num = sp.Poly(sp.expand(num), Y)
    den = sp.Poly(sp.expand(den), Y)
    red = lambda q: sp.Poly(q.as_expr().subs(Y, Y), Y).rem(sp.Poly(Y ** 2 - P, Y))  # noqa: E731
    nr, dr = red(num), red(den)
    # (a + bY)/(c + eY) = (a + bY)(c - eY)/(c^2 - e^2 P)
    a, b = [nr.as_expr().coeff(Y, k) for k in (0, 1)]
    c, e = [dr.as_expr().coeff(Y, k) for k in (0, 1)]
    D = sp.cancel(c ** 2 - e ** 2 * P)
    A = sp.cancel((a * c - b * e * P) / D)
    B = sp.cancel((b * c - a * e) / D)
    return A, sp.cancel(B * P)


def residues(C, P, d):
    """Numerical residues of C/y dx at the unramified poles of C (finite) and at infinity (d even)."""
    out = []
    Cn, Cd = sp.fraction(sp.cancel(C))
    Pf = sp.lambdify(x, P, "mpmath")
    Cf = sp.lambdify(x, C, "mpmath")
    roots_P = nroots(P, x)
    if sp.degree(Cd, x) > 0:
        for fac, _ in sp.factor_list(Cd)[1]:
            if sp.rem(sp.Poly(P, x), sp.Poly(fac, x)).is_zero:
                continue  # poles at branch points: residue 0 by parity
            for a in nroots(fac, x):
                a = mp.mpc(complex(a))
                others = [mp.mpc(r) for r in nroots(Cd, x)] + \
                    [mp.mpc(r) for r in roots_P]
                dist = min([abs(a - o) for o in others if abs(a - o) > mp.mpf(10) ** -20] + [mp.mpf(1)])
                rad = dist / 4
                Pa = Pf(a)
                sPa = mp.sqrt(Pa)
                h = lambda th: (lambda z: Cf(z) / (sPa * mp.sqrt(Pf(z) / Pa)) * 1j * rad * mp.expj(th))(
                    a + rad * mp.expj(th))
                out.append(abs(mp.quad(h, [0, mp.pi, 2 * mp.pi]) / (2j * mp.pi)))
    if d % 2 == 0:
        u = sp.Symbol("u")
        Q = sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u)))
        G = sp.cancel(-C.subs(x, 1 / u) * u ** (sp.Rational(d, 2) - 2))
        Gf = sp.lambdify(u, G, "mpmath")
        Qf = sp.lambdify(u, Q, "mpmath")
        sing = nroots(sp.fraction(G)[1] * Q, u)
        rad = (min([abs(s) for s in sing]) / 4) if sing else mp.mpf("0.25")
        Q0 = Qf(mp.mpf(0))
        h = lambda th: (lambda z: Gf(z) / (mp.sqrt(Q0) * mp.sqrt(Qf(z) / Q0)) * 1j * rad * mp.expj(th))(
            rad * mp.expj(th))
        out.append(abs(mp.quad(h, [0, mp.pi, 2 * mp.pi]) / (2j * mp.pi)))
    return out


def triage(f):
    cls, data = classify(f)
    if cls == "genus 0":
        return cls, data
    P, d = data["P"], data["d"]
    A, C = split_AC(f, P)
    res = residues(C, P, d)
    g = (d + 1) // 2 - 1
    kind = "residue-free" if all(r < mp.mpf(10) ** -25 for r in res) else "residues"
    return kind, dict(P=str(P), d=d, genus=g, A=str(A), C=str(C), C_zero=(C == 0),
                      max_res=float(max(res)) if res else 0.0)


def entries(rubi_dir):
    for path in sorted(Path(rubi_dir).glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            try:
                f = parse_mathematica(p[0])
                F = parse_mathematica(p[3])
            except Exception:  # noqa: BLE001
                continue
            if f.free_symbols != {x}:
                continue
            yield path.name, lineno, f, F


def selftest():
    cases = [("1/(x*sqrt(x**3+1))", "residues"), ("1/sqrt(x**3+1)", "residue-free"),
             ("3*x**2/(2*sqrt(x**3+1))", "residue-free"), ("x/sqrt(1-x**3)", "residue-free"),
             ("1/sqrt(x**4+1)", "residue-free"), ("x**2/sqrt(x**4+1)", "residue-free"), ("x/sqrt(x**4+1)", "residues"),
             ("1/sqrt(x**2+1)", "genus 0"), ("sqrt(x)*sqrt(x**3+1)", "Out"),
             ("exp(x)", "Out"), ("sqrt(sqrt(x) + 1)", "Out")]
    bad = 0
    for s, want in cases:
        try:
            got = triage(sp.sympify(s))[0]
        except Out as o:
            got = "Out"
        ok = got == want
        bad += not ok
        print(("ok   " if ok else "FAIL ") + f"{s}: {got} (want {want})")
    print(f"{bad} failure(s)")
    return bad


def main(argv):
    if argv[1:2] == ["--selftest"]:
        return 1 if selftest() else 0
    rubi_dir = argv[1]
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    cnt, rows = Counter(), []
    for fname, lineno, f, F in entries(rubi_dir):
        funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
        special = sorted(funcs - ELEMENTARY)
        rubi = "special" if special else "elementary"
        try:
            kind, data = triage(f)
        except Out as o:
            kind, data = f"out: {o}", {}
        except Exception as ex:  # noqa: BLE001
            kind, data = f"error: {type(ex).__name__}", {}
        cnt[(kind, rubi)] += 1
        rows.append(dict(file=fname, line=lineno, f=str(f), kind=kind, rubi=rubi, special=special,
                         **{k: v for k, v in data.items()}))
    total = sum(cnt.values())
    print(f"parameter-free entries: {total}")
    for (kind, rubi), n in sorted(cnt.items()):
        print(f"  {n:5d}  {kind:45s} Rubi {rubi}")
    gen = Counter((r["kind"], r.get("genus")) for r in rows if r["kind"] in ("residue-free", "residues"))
    print("genus >= 1 by genus:", dict(sorted(gen.items(), key=str)))
    if out_json:
        Path(out_json).write_text(json.dumps(rows, indent=1, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
