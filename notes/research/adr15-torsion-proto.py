"""ADR 0015 research (untrusted, numerical): the order of the residue divisors of the Rubi-special
entries with irrational residues on y^2 = P (genus 1: every one has deg P = 3 or 4).

For each entry:
1. ADR 0013's Hermite step over Q (its `hermite_simple`): the odd remainder c_r/y, c_r = G/Dn.
2. The residues of the 1-form (G/Dn)/y dx, numerically (mpmath, 80 digits): at the two places
   (alpha, +-y(alpha)) over each root alpha of Dn, +-s/y(alpha) with s = G(alpha)/Dn'(alpha); at the
   places over infinity (deg 4), from the expansion of y there. Their sum must vanish.
3. A Q-basis e_1..e_r of the Q-span of the residues (PSLQ on Re + t*Im, t generic), and each
   residue's rational coordinates: the components E_k = sum_P r_{k,P} [P], each of degree 0.
4. Each component as a point S_k of the curve's Jacobian = E(C): the curve mapped to a
   Weierstrass cubic over C (deg 3: (a x, a y); deg 4: x = r + 1/X at a root r of P, y = Y/X^2;
   the places over infinity go to (0, +-sqrt(lc))), and S_k = sum n_{k,P} P (n = r * common
   denominator). Then the multiples j*S_k for j = 1..N: torsion of order j if j*S_k = O.
5. An entry's log part is torsion iff every component is. "Infinite order" here means: no multiple
   up to N vanishes (numerical; untrusted). Torsion of points over number fields of small degree
   is bounded (Merel), and N = 120 exceeds every order known for degree <= 4 by a margin; a
   certificate needs 2b-3's theorem (reduction at two good primes).

Controls: the two Rubi-special entries with rational residues (ADR 0013: torsion, m = 3 or 6) and
a rational-residue elementary entry must come out torsion; the point (3, 5) on y^2 = x^3 - 2
(a generator of the Mordell-Weil group, infinite order) must not.

Usage: ~/venvs/risch/bin/python -I notes/research/adr15-torsion-proto.py [--selftest] [--all OUT]
(--all: all 126 irrational-residue entries; the 60 Rubi-elementary ones are controls, each must be
torsion.)
"""
import json
import sys
from collections import Counter
from pathlib import Path

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import hyp_frontend as H  # noqa: E402

x = H.x
mp.mp.dps = 100
TOL = mp.mpf(10) ** -40
N_MAX = 120


def _adr13():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "adr13proto", Path(__file__).resolve().parent / "adr13-producer-proto.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


A13 = _adr13()


def npoly(e):
    return [mp.mpf(sp.Rational(c).p) / sp.Rational(c).q for c in sp.Poly(e, x).all_coeffs()]


def peval(cs, v):
    return mp.polyval(cs, v)


def residues(P, G, Dn):
    """[(point (xv, yv) or ('inf', sign), residue)] numerically."""
    Pc, Gc, Dc = npoly(P), npoly(G), npoly(Dn)
    dDc = npoly(sp.diff(Dn, x))
    out = []
    if sp.degree(Dn, x) > 0:
        for a in mp.polyroots(Dc, maxsteps=400, extraprec=400):
            a = mp.findroot(lambda v: peval(Dc, v), a, tol=mp.mpf(10) ** -95) if sp.degree(Dn, x) > 1 else a
            s = peval(Gc, a) / peval(dDc, a)
            yv = mp.sqrt(peval(Pc, a))
            out.append(((a, yv), s / yv))
            out.append(((a, -yv), -s / yv))
    d = int(sp.degree(P, x))
    if d % 2 == 0:
        # residue at infinity of (G/Dn)/y dx: with x = 1/u, dx = -du/u^2, y = +-sqrt(lc) x^2 S(u)
        u = sp.Symbol("u")
        lc = sp.Poly(P, x).LC()
        S = sp.series(sp.sqrt(sp.expand(sp.cancel(u ** d * P.subs(x, 1 / u)) / lc)), u, 0, 12).removeO()
        f = sp.cancel(G.subs(x, 1 / u) / Dn.subs(x, 1 / u))           # G/Dn at x = 1/u
        # (G/Dn)/y dx = f(u) / (sqrt(lc) u^-2 S) * (-du/u^2) = -f(u) / (sqrt(lc) S) du
        ser = sp.series(-f / S, u, 0, 3).removeO()
        r = ser.coeff(u, -1)
        rv = mp.mpf(sp.Rational(r).p) / sp.Rational(r).q / mp.sqrt(mp.mpf(sp.Rational(lc).p) / sp.Rational(lc).q)
        if r != 0:
            out.append((("inf", 1), rv))
            out.append((("inf", -1), -rv))
    return out


def qbasis(vals):
    """A Q-basis (indices) of the Q-span of complex numbers, and each value's rational coordinates."""
    t = mp.sqrt(2) + mp.pi / 7
    re = [mp.re(v) + t * mp.im(v) for v in vals]
    basis, coords = [], []
    for i, v in enumerate(re):
        if abs(vals[i]) < TOL:
            coords.append([sp.Integer(0)] * len(basis))
            continue
        rel = mp.pslq([re[j] for j in basis] + [v], maxcoeff=10 ** 8, maxsteps=10 ** 6,
                      tol=TOL) if basis else None
        if rel and rel[-1] != 0:
            coords.append([sp.Rational(-rel[k], rel[-1]) for k in range(len(basis))])
        else:
            basis.append(i)
            coords.append(None)
    out = []
    for i, c in enumerate(coords):
        if c is None:
            c = [sp.Integer(1) if basis[k] == i else sp.Integer(0) for k in range(len(basis))]
        out.append(c + [sp.Integer(0)] * (len(basis) - len(c)))
    return basis, out


class Curve:
    """y^2 = P over C as Y^2 = X^3 + a2 X^2 + a4 X + a6, with the map of points."""

    def __init__(self, P):
        self.d = int(sp.degree(P, x))
        cs = npoly(P)
        if self.d == 3:
            a, b, c, dd = cs
            self.a = a
            self.W = (b, a * c, a * a * dd)
            self.r = None
        else:
            r0 = mp.polyroots(cs, maxsteps=400, extraprec=400)[0]
            self.r = mp.findroot(lambda v: peval(cs, v), r0, tol=mp.mpf(10) ** -95)
            Xs = sp.Symbol("X")
            # Q(X) = X^4 * P(r + 1/X), a cubic: coefficients numerically
            pts = [mp.mpf(k) for k in range(1, 6)]
            vals = [peval(cs, self.r + 1 / X) * X ** 4 for X in pts]
            q = mp.lu_solve(mp.matrix([[X ** 3, X ** 2, X, 1] for X in pts[:4]]),
                            mp.matrix(vals[:4]))
            q3, q2, q1, q0 = q[0], q[1], q[2], q[3]
            self.a = q3
            self.W = (q2, q3 * q1, q3 * q3 * q0)
            self.lc = cs[0]

    def point(self, P):
        """A place of y^2 = P (finite (xv, yv), or ('inf', +-1)) as a point of the cubic, or None
        (the point at infinity O)."""
        if self.d == 3:
            xv, yv = P
            return (self.a * xv, self.a * yv)
        if P[0] == "inf":
            X, Y = mp.mpf(0), P[1] * mp.sqrt(self.lc)
        else:
            xv, yv = P
            if abs(xv - self.r) < TOL:
                return None
            X = 1 / (xv - self.r)
            Y = yv * X ** 2
        return (self.a * X, self.a * Y)

    def on(self, Q):
        if Q is None:
            return True
        a2, a4, a6 = self.W
        X, Y = Q
        return abs(Y ** 2 - (X ** 3 + a2 * X ** 2 + a4 * X + a6)) < mp.mpf(10) ** -30 * (1 + abs(X) ** 3)

    def add(self, Pt, Qt):
        if Pt is None:
            return Qt
        if Qt is None:
            return Pt
        a2, a4, a6 = self.W
        (x1, y1), (x2, y2) = Pt, Qt
        if abs(x1 - x2) < TOL * (1 + abs(x1)):
            if abs(y1 + y2) < TOL * (1 + abs(y1)):
                return None
            lam = (3 * x1 ** 2 + 2 * a2 * x1 + a4) / (2 * y1)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam ** 2 - a2 - x1 - x2
        return (x3, -(y1 + lam * (x3 - x1)))

    def mul(self, n, Pt):
        out, base = None, Pt
        if n < 0:
            n, base = -n, (None if Pt is None else (Pt[0], -Pt[1]))
        while n:
            if n & 1:
                out = self.add(out, base)
            base = self.add(base, base)
            n >>= 1
        return out


def order(C, S):
    acc = None
    for j in range(1, N_MAX + 1):
        acc = C.add(acc, S)
        if acc is None:
            return j
    return None


def analyse(P, B):
    """(The front end's cross-check sets mpmath to 40 digits; work at 100.)"""
    with mp.workdps(100):
        return _analyse(P, B)


def _analyse(P, B):
    c = sp.cancel(B * P)
    h, _ = A13.hermite_simple(c, P)
    if h is None:
        return {"why": "hermite"}
    cr = sp.cancel(c - (2 * P * sp.diff(h, x) + sp.diff(P, x) * h) / 2)
    G, Dn = sp.fraction(cr)
    res = residues(P, sp.expand(G), sp.expand(Dn))
    if not res:
        return {"why": "no residues"}
    tot = sum(r for _, r in res)
    basis, coords = qbasis([r for _, r in res])
    C = Curve(P)
    comps = []
    for k in range(len(basis)):
        rk = [co[k] for co in coords]
        den = sp.ilcm(1, 1, *[r.q for r in rk])
        n = [int(r * den) for r in rk]
        deg0 = sum(n) == 0
        S = None
        for (pl, _), nk in zip(res, n):
            if nk:
                Q = C.point(pl)
                if not C.on(Q):
                    return {"why": "a point not on the cubic (numerics)"}
                S = C.add(S, C.mul(nk, Q))
        o = order(C, S) if S is not None else 1
        comps.append({"basis_value": mp.nstr(res[basis[k]][1], 12), "deg0": deg0, "order": o})
    return {"rank": len(basis), "sum_residues": mp.nstr(abs(tot), 3), "components": comps,
            "torsion": all(cmp["order"] for cmp in comps)}


def control_point():
    """(3, 5) on y^2 = x^3 - 2: infinite order."""
    C = Curve(x ** 3 - 2)
    return order(C, C.point((mp.mpf(3), mp.mpf(5))))


def selftest():
    bad = 0
    o = control_point()
    print(("ok   " if o is None else "FAIL ") + f"(3,5) on y^2 = x^3 - 2: order {o} (expected none)")
    bad += o is not None
    for t in ["x/((2-x)*sqrt(x**3+1))", "x/((x+2)*sqrt(1-x**3))", "1/(x*sqrt(x**3+1))",
              "1/(x*sqrt(x**4+1))"]:
        pr = H.translate(H.g0.parse(t))
        a = analyse(pr.P, pr.B)
        ok = a.get("torsion") is True
        print(("ok   " if ok else "FAIL ") + f"{t}: torsion expected; {a}")
        bad += not ok
    return bad


def one(r):
    import signal

    def al(*a):
        raise TimeoutError
    signal.signal(signal.SIGALRM, al)
    signal.alarm(300)
    out = {k: r[k] for k in ("file", "line", "mathematica", "sympy", "rubi")}
    try:
        pr = H.translate(H.g0.parse(r["sympy"]))
        out["degP"] = int(sp.degree(pr.P, x))
        out.update(analyse(pr.P, pr.B))
    except TimeoutError:
        out["why"] = "timeout 300 s"
    except Exception as ex:  # noqa: BLE001
        out["why"] = f"error {type(ex).__name__}: {str(ex)[:100]}"
    signal.alarm(0)
    return out


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(1 if selftest() else 0)
    if "--all" in sys.argv:
        from multiprocessing import Pool
        root = Path(__file__).resolve().parents[2]
        rows = [r for r in json.load(open(root / "corpus" / "hyp_results.json"))
                if r.get("log_outcome", "").startswith("log producer: irrational")]
        with Pool(4) as pool:
            out = pool.map(one, rows, chunksize=1)
        print(len(rows), "entries with irrational residues (the Rubi-elementary ones are controls:"
              " each must be torsion)")
        print(Counter((o["rubi"], "torsion" if o.get("torsion") else "infinite order"
                       if "torsion" in o else o.get("why")) for o in out))
        json.dump(out, open(sys.argv[sys.argv.index("--all") + 1], "w"), indent=1)
