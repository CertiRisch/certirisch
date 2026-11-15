"""G3 prototype driver: honest certificates on four curves, independent validations, and controls.

Validations (independent of the checker): Hess Cor. 5.5 (sum d_i = deg D + 1 - g - n, which uses
Riemann-Roch and the genus, neither of which the checker uses); Riemann-Roch's l(D) when
deg D > 2g - 2 or deg D < 0; expected l(D) worked out by hand.
Controls: each forgery must be refused by `check`; each honest variant must pass.
Usage: ~/venvs/risch/bin/python -I scripts/gc/test_rr.py
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from curves import *  # noqa

# (curve, D, fibre keys for Pi, expected l(D) or None)
CASES = [
    ("E1", {}, [], 1),
    ("E1", {"Einf": 1}, [], 1),
    ("E1", {"Einf": 3}, [], 3),
    ("E1", {"E(0,1)": 1, "Einf": -1}, ["x"], 0),
    ("E1", {"E(0,1)": 1, "E(0,-1)": 1}, ["x"], 2),
    ("E1", {"E(0,1)": 3, "Einf": -1}, ["x"], 2),
    ("H2", {}, [], 1),
    ("H2", {"Hinf": 2}, [], 2),
    ("H2", {"Hinf": 5}, [], 4),
    ("H2", {"Hw": 1}, ["x**5 - x + 1"], 4),
    ("H2", {"Hw": 2}, ["x**5 - x + 1"], 9),
    ("H2", {"Hw": 3, "Hinf": -1}, ["x**5 - x + 1"], None),
    ("H2", {"H(0,1)": 1, "H(1,-1)": 1}, ["x", "x - 1"], 1),
    ("H2", {"H(0,1)": 3, "H(1,1)": -1, "Hinf": 2}, ["x", "x - 1"], 3),
    ("P3", {}, [], 1),
    ("P3", {"Pinf": 3}, [], 2),
    ("P3", {"Pinf": 4}, [], 3),
    ("P3", {"Pinf": 6}, [], 4),
    ("P3", {"Pinf": 8}, [], 6),
    ("P3", {"P(0,w)": 1}, ["x"], 1),
    ("P3", {"Pinf": 6, "P(0,1)": -1, "P(0,w)": -1}, ["x"], 2),
    ("P3", {"Pram": 2, "P(2,17^1/3)": 1}, ["x**4 + 1", "x - 2"], 9),
    ("P3", {"Pram": 5, "P(0,1)": -2, "Pinf": 1}, ["x**4 + 1", "x"], None),
    ("S1", {}, ["x"], 1),
    ("S1", {"Sinf": 3}, ["x"], 3),
    ("S1", {"S(0,+)": 1}, ["x"], 1),
    ("S1", {"S(1,sqrt3)": 1}, ["x", "x - 1"], 2),
    ("S1", {"S(0,+)": 2, "Sinf": -1}, ["x"], 1),
]

_SETUP = {}


def get(name):
    if name not in _SETUP:
        _SETUP[name] = setup(name)
    return _SETUP[name]


def degD(fibs, finf, D):
    allp = {P.name: P for f in list(fibs.values()) + [finf] for P in f.places}
    return sum(m * allp[k].deg() for k, m in D.items())


REASONS = {}


def refused(fn):
    try:
        fn()
    except Reject as e:
        k = str(e).split()[0]
        REASONS[k] = REASONS.get(k, 0) + 1
        return str(e)
    except AssertionError as e:   # a crash, not a refusal: tallied separately
        REASONS["CRASH"] = REASONS.get("CRASH", 0) + 1
        return "assert: " + str(e)
    return None


def main(cases=None):
    global CASES
    if cases is not None:
        CASES = cases
    fails = []
    nneg = npos = 0
    t00 = time.time()
    for ci, (cname, D, keys, expect) in enumerate(CASES):
        C, B, fibs, finf, g = get(cname)
        fl = [fibs[k] for k in keys]
        t0 = time.time()
        cert = produce(C, B, fl, finf, D)
        tp = time.time() - t0
        t0 = time.time()
        basis, v = check(C, B, fl, finf, D, cert)
        tc = time.time() - t0
        dD = degD(fibs, finf, D)
        ell = len(basis)
        sd = sum(cert["d"])
        notes = []
        if sd != dD + 1 - g - C.n:
            fails.append(f"case {ci}: Cor 5.5 sum d = {sd}, expected {dD + 1 - g - C.n}")
        if dD > 2 * g - 2 and ell != dD - g + 1:
            fails.append(f"case {ci}: Riemann-Roch l = {ell}, expected {dD - g + 1}")
        if dD < 0 and ell != 0:
            fails.append(f"case {ci}: deg < 0 but l = {ell}")
        if expect is not None and ell != expect:
            fails.append(f"case {ci}: l = {ell}, expected {expect}")
        print(f"[{ci:2}] {cname} D={D} Pi={keys}: deg {dD}, d={cert['d']}, l(D)={ell} "
              f"(produce {tp:.1f}s, check {tc:.1f}s)")

        # ---- negative controls (forgeries rebuilt with every witness the forger can supply)
        d = cert["d"]
        n = C.n
        negs = []
        jmax = max(range(n), key=lambda j: d[j])
        if d[jmax] >= 0:
            dd = list(d); dd[jmax] -= 1
            negs.append(("missing element (d_j - 1)", dd, v, fl))
        dd = list(d); dd[jmax] += 1
        negs.append(("extra element (d_j + 1)", dd, v, fl))
        if n >= 2:
            jmin = min(range(n), key=lambda j: d[j])
            if jmin != jmax:
                dd = list(d); dd[jmax] -= 1; dd[jmin] += 1
                negs.append(("moved element (sum d kept)", dd, v, fl))
        for f in fl:
            vv = list(v); vv[0] = scal(K.convert(f.pi), v[0])
            negs.append((f"v_0 times pi={f.pi} (in Pi)", d, vv, fl))
        extra = [f for k, f in fibs.items() if k not in keys]
        if extra:
            f2 = extra[0]
            vv = list(v); vv[0] = scal(K.convert(f2.pi), v[0])
            negs.append((f"v_0 times rho={f2.pi}, rho added to Pi", d, vv, fl + [f2]))
            negs.append((f"v_0 times rho={f2.pi}, rho not in Pi", d, vv, fl))
        for f in fl:
            vv = list(v); vv[0] = scal(K.one / K.convert(f.pi), v[0])
            negs.append((f"v_0 divided by pi={f.pi}", d, vv, fl))
            dp = f.degpi()
            vv = [scal(K.one / K.convert(f.pi), vj) for vj in v]
            negs.append((f"all v_j / pi={f.pi}, d_j + deg pi", [dj + dp for dj in d], vv, fl))
            vv = list(v); vv[0] = scal(K.convert(f.pi), v[0])
            negs.append((f"v_0 times pi={f.pi}, d_0 - deg pi", [d[0] - dp] + d[1:], vv, fl))
        for k2, f2 in fibs.items():
            if k2 in keys:
                continue
            dp = f2.degpi()
            vv = list(v); vv[0] = scal(K.convert(f2.pi), v[0])
            negs.append((f"v_0 times rho={f2.pi} not in Pi, d_0 - deg rho", [d[0] - dp] + d[1:], vv, fl))
            vv = [scal(K.one / K.convert(f2.pi), vj) for vj in v]
            negs.append((f"all v_j / rho={f2.pi} not in Pi, d_j + deg rho", [dj + dp for dj in d], vv, fl))
        if n >= 2:
            vv = list(v); vv[0] = vadd(v[0], scal(Kpow_x(max(d) - min(d) + 2), v[1]))
            negs.append(("non-reduced basis (v_0 += x^big v_1)", d, vv, fl))
        for name, dd, vv, ff in negs:
            def forge(dd=dd, vv=vv, ff=ff):
                fc = finish(C, B, ff, finf, D, vv, dd, lenient=True)
                check(C, B, ff, finf, D, fc)
            r = refused(forge)
            nneg += 1
            if r is None:
                fails.append(f"case {ci}: forgery passed: {name}")
        # wrong divisor: the certificate of D, checked against D + P for a place P in a fibre
        placesPi = [P for f in fl for P in f.places] + finf.places
        P = placesPi[0]
        D2 = dict(D); D2[P.name] = D2.get(P.name, 0) + 1
        nneg += 1
        if refused(lambda: check(C, B, fl, finf, D2, cert)) is None:
            fails.append(f"case {ci}: D's certificate passed for D + {P.name}")
        # forged left inverse
        fc = dict(cert)
        Lf = cert["Linf"].copy(); Lf[0, 0] += 1
        fc["Linf"] = Lf
        nneg += 1
        if refused(lambda: check(C, B, fl, finf, D, fc)) is None:
            fails.append(f"case {ci}: a perturbed L_inf passed")
        # a dropped place
        if finf.places and fl:
            f0 = fl[0]
            if len(f0.places) > 1:
                fl2 = [Fibre(f0.pi, f0.places[:-1])] + fl[1:]
                D3 = {k: m for k, m in D.items() if k != f0.places[-1].name}
                nneg += 1
                if refused(lambda: check(C, B, fl2, finf, D3, finish(C, B, fl2, finf, D3, v, d,
                                                                       lenient=True))) is None:
                    fails.append(f"case {ci}: a fibre with a dropped place passed")
        # g too small (the positive part of D not covered)
        if any(k > 0 for k in cert["gexp"]):
            fc = dict(cert); fc["gexp"] = [0] * len(cert["gexp"])
            nneg += 1
            if refused(lambda: check(C, B, fl, finf, D, fc)) is None:
                fails.append(f"case {ci}: g = 1 passed")
        # zero column of N
        fc = dict(cert)
        fc["N"] = [[(A.zero if j == 0 else e) for j, e in enumerate(r)] for r in cert["N"]]
        nneg += 1
        if refused(lambda: check(C, B, fl, finf, D, fc)) is None:
            fails.append(f"case {ci}: N with a zero column passed")

        # ---- positive controls
        # unimodular change v_a += lam v_b with d_a <= d_b, deg lam <= d_b - d_a
        if n >= 2:
            a_, b_ = sorted(range(n), key=lambda j: d[j])[:2]
            lam = Kpow_x(d[b_] - d[a_]) if d[b_] >= d[a_] else None
            if lam is not None:
                vv = list(v); vv[a_] = vadd(v[a_], scal(lam + K.one, v[b_]))
                fc = finish(C, B, fl, finf, D, vv, d)
                b2, _ = check(C, B, fl, finf, D, fc)
                npos += 1
                if len(b2) != ell:
                    fails.append(f"case {ci}: unimodular variant changed l")
        # Pi with an extra fibre where D is 0
        extra = [f for k, f in fibs.items() if k not in keys]
        if extra:
            fc = finish(C, B, fl + [extra[0]], finf, D, v, d)
            check(C, B, fl + [extra[0]], finf, D, fc)
            npos += 1
    print("refusal reasons:", dict(sorted(REASONS.items())))
    print(f"\n{len(CASES)} honest certificates checked; {npos} positive and {nneg} negative "
          f"controls; {time.time() - t00:.0f} s")
    if fails:
        print("FAILED:\n  " + "\n  ".join(fails))
        return 1
    print("all passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
