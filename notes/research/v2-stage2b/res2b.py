"""Stage 2b triage (untrusted): the residues of the 202 'residues' entries, numerically, and
# Usage: ~/venvs/risch/bin/python -I notes/research/v2-stage2b/<this>.py TRIAGE_JSON
# (TRIAGE_JSON: the --json output of notes/research/adr11-rubi-alg-triage.py). Untrusted triage.
whether each is rational (or its algebraic degree)."""
import json, sys
from collections import Counter
import mpmath as mp, sympy as sp
mp.mp.dps = 60
x = sp.Symbol("x"); u = sp.Symbol("u")
rows = [r for r in json.load(open(sys.argv[1])) if r["kind"] == "residues"]
def nroots(p, var):
    p = sp.Poly(sp.sqf_part(sp.Poly(p, var)), var)
    if p.degree() <= 0: return []
    return [mp.mpc(complex(r)) for r in p.nroots(n=50, maxsteps=200)]
def deg_of(r):
    for d in range(1, 9):
        p = mp.findpoly(r.real if abs(r.imag) < mp.mpf(10)**-40 else r, d, maxcoeff=10**8) if abs(r.imag) < mp.mpf(10)**-40 else None
        if p: return d, p
    return None, None
out = []; cnt = Counter()
for r in rows:
    P = sp.sympify(r["P"]); C = sp.sympify(r["C"]); d = r["d"]
    Cn, Cd = sp.fraction(sp.cancel(C))
    Pf = sp.lambdify(x, P, "mpmath"); Cf = sp.lambdify(x, C, "mpmath")
    res = []; places = []
    rP = nroots(P, x)
    for fac, _ in sp.factor_list(Cd)[1]:
        if sp.rem(sp.Poly(P, x), sp.Poly(fac, x)).is_zero: continue
        for a in nroots(fac, x):
            others = nroots(Cd, x) + rP
            dist = min([abs(a - o) for o in others if abs(a - o) > mp.mpf(10)**-30] + [mp.mpf(1)])
            rad = dist / 4; Pa = Pf(a); sPa = mp.sqrt(Pa)
            h = lambda th: Cf(a + rad*mp.expj(th)) / (sPa*mp.sqrt(Pf(a + rad*mp.expj(th))/Pa)) * 1j*rad*mp.expj(th)
            res.append(mp.quad(h, [0, mp.pi, 2*mp.pi]) / (2j*mp.pi)); places.append("finite")
    if d % 2 == 0:
        Q = sp.expand(sp.cancel(u**d * P.subs(x, 1/u))); G = sp.cancel(-C.subs(x, 1/u) * u**(sp.Rational(d, 2) - 2))
        Gf = sp.lambdify(u, G, "mpmath"); Qf = sp.lambdify(u, Q, "mpmath")
        sing = nroots(sp.fraction(G)[1] * Q, u); sing = [s for s in sing if abs(s) > mp.mpf(10)**-30]; rad = (min([abs(s) for s in sing]) / 4) if sing else mp.mpf("0.25")
        Q0 = Qf(mp.mpf(0))
        h = lambda th: Gf(rad*mp.expj(th)) / (mp.sqrt(Q0)*mp.sqrt(Qf(rad*mp.expj(th))/Q0)) * 1j*rad*mp.expj(th)
        res.append(mp.quad(h, [0, mp.pi, 2*mp.pi]) / (2j*mp.pi)); places.append("infinity")
    nz = [(p, z) for p, z in zip(places, res) if abs(z) > mp.mpf(10)**-25]
    real = all(abs(z.imag) < mp.mpf(10)**-30 for _, z in nz)
    degs = []
    for _, z in nz:
        dd = None
        for k in range(1, 9):
            if abs(z.imag) > mp.mpf(10)**-30:
                break
            if mp.findpoly(z.real, k, maxcoeff=10**9):
                dd = k; break
        degs.append(dd)
    where = "+".join(sorted(set(p for p, _ in nz)))
    rational = all(k == 1 for k in degs)
    key = (where, "rational" if rational else ("real algebraic deg " + str(max([k for k in degs if k] or [0])) if real and all(degs) else "non-real or unidentified"))
    cnt[key] += 1
    out.append(dict(file=r["file"], line=r["line"], f=r["f"], rubi=r["rubi"], genus=r["genus"], d=d, where=where, rational=rational, degs=degs, nres=len(nz), res=[mp.nstr(z, 15) for _, z in nz]))
json.dump(out, open("/home/claude/scratch/f2/res2b.json", "w"), indent=1)
for k, n in sorted(cnt.items(), key=str): print(n, k)
c2 = Counter((o["where"], o["rational"], o["rubi"], o["genus"]) for o in out)
for k, n in sorted(c2.items(), key=str): print("  ", n, k)
