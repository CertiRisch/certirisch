#!/usr/bin/env python3
"""Untrusted producer for Risch.NF.checkIrrZ (ADR 0033; moved from ~/scratch/adr33/py for ADR 0045's
producer `prodP.py`, the lead, 2026-11-21).

Input: m monic over Q (ascending coefficients, Fractions). Output: a ZCert as Lean syntax,
plus statistics. Uses sympy's GF(p) factorization and Zassenhaus Hensel lifting.
"""
import sys, math, json, time, itertools
from fractions import Fraction
from sympy import ZZ, isprime, nextprime
from sympy.polys.galoistools import gf_factor_sqf, gf_sqf_p, gf_gcdex, gf_pow_mod, gf_sub, gf_rem, gf_from_int_poly
from sympy.polys.factortools import dup_zz_hensel_lift
from sympy.ntheory import primefactors

def asc(d): return list(reversed(d))
def desc(a): return list(reversed(a))

def scale(m):
    n = len(m) - 1
    D = 1
    for c in m: D = math.lcm(D, Fraction(c).denominator)
    f = [Fraction(m[i]) * D ** (n - i) for i in range(n + 1)]
    assert all(c.denominator == 1 for c in f)
    return D, [int(c) for c in f]

def rabin_wit(g, p):
    """g: descending monic over GF(p). Witness pairs (s,t) ascending, per prime r | deg g."""
    n = len(g) - 1
    out = []
    for r in primefactors(n):           # sorted, deduplicated = primeFactorsList.dedup order
        k = n // r
        xq = [1, 0]
        for _ in range(k): xq = gf_pow_mod(xq, p, g, p, ZZ)
        h = gf_sub(xq, gf_rem([1, 0], g, p, ZZ), p, ZZ)
        s, t, d = gf_gcdex(h, g, p, ZZ)
        assert d == [1], (g, r, d)
        out.append((asc([int(c) for c in s]) or [0], asc([int(c) for c in t]) or [0]))
    return out

def modfac(fz, p):
    fd = gf_from_int_poly(desc(fz), p)
    if not gf_sqf_p(fd, p, ZZ): return None
    lc, facs = gf_factor_sqf(fd, p, ZZ)
    assert lc == 1
    facs = [[int(c) for c in g] for g in facs]
    return {"p": p, "facs": [asc(g) for g in facs], "rabin": [rabin_wit(g, p) for g in facs],
            "degs": [len(g) - 1 for g in facs], "desc": facs}

def subsums(ds):
    s = {0}
    for d in ds: s |= {x + d for x in s}
    return s

def allowed_of(n, pats):
    return [d for d in range(1, n) if all(d in subsums(pt["degs"]) for pt in pats)]

def produce(m, max_primes=60, patience=8, pstart=3, lift_choice="fewest"):
    n = len(m) - 1
    D, fz = scale(m)
    if n == 1: return {"D": 1, "pats": [], "k": 0, "lifts": [], "n": 1, "fz": fz}
    pats, p, tried = [], pstart - 1, 0
    best = None; stale = 0
    while tried < max_primes:
        p = int(nextprime(p)); tried += 1
        mf = modfac(fz, p)
        if mf is None: continue
        before = len(allowed_of(n, pats)) if pats else n
        pats.append(mf)
        al = allowed_of(n, pats)
        if not al: break
        stale = stale + 1 if len(al) == before else 0
        if stale >= patience: break
    al = allowed_of(n, pats)
    # keep only the primes that shrink `allowed` (greedy), plus the lifting prime
    keep = []
    for pt in pats:
        if not keep or len(allowed_of(n, keep + [pt])) < len(allowed_of(n, keep)): keep.append(pt)
    if not al:
        return {"D": D, "pats": keep, "k": 0, "lifts": [], "allowed": [], "n": n, "fz": fz}
    lp = min(pats, key=lambda pt: len(pt["facs"])) if lift_choice == "fewest" else pats[0]
    keep = [lp] + [pt for pt in keep if pt is not lp]
    c = math.comb(n // 2, n // 4)
    normsq = sum(a * a for a in fz)
    q = lp["p"]; k = 1
    while (q ** k) ** 2 <= 4 * c * c * normsq: k += 1
    if len(lp["desc"]) == 1:
        lifts = [fz]
    else:
        lifts = dup_zz_hensel_lift(ZZ(q), [ZZ(a) for a in desc(fz)], [[ZZ(a) for a in g] for g in lp["desc"]], k, ZZ)
        lifts = [asc([int(a) % q ** k for a in g]) for g in lifts]
    return {"D": D, "pats": keep, "k": k, "lifts": lifts, "allowed": al, "n": n, "fz": fz}

def lean_list(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def lean_cert(c):
    pats = []
    for pt in c["pats"]:
        rab = "[" + ", ".join("[" + ", ".join(f"({lean_list(s)}, {lean_list(t)})" for s, t in w) + "]" for w in pt["rabin"]) + "]"
        pats.append(f"⟨{pt['p']}, [{', '.join(lean_list(g) for g in pt['facs'])}], {rab}⟩")
    return f"⟨{c['D']}, [{', '.join(pats)}], {c['k']}, [{', '.join(lean_list(g) for g in c['lifts'])}]⟩"

def stats(c):
    n = c["n"]; r = len(c["lifts"])
    subsets = sum(1 for k in range(r + 1) for S in itertools.combinations(range(r), k)
                  if (lambda d: d in c.get("allowed", []) and 2 * d <= n)(sum(len(c["lifts"][j]) - 1 for j in S)))
    size = len(lean_cert(c))
    return {"n": n, "primes": [pt["p"] for pt in c["pats"]], "patterns": [pt["degs"] for pt in c["pats"]],
            "allowed": c.get("allowed"), "lift_p": c["pats"][0]["p"] if c["lifts"] else None,
            "k": c["k"], "r": r, "2^r": 2 ** r, "subsets_checked": subsets, "chars": size}

if __name__ == "__main__":
    m = [Fraction(x) for x in json.loads(sys.argv[1])]
    t = time.time(); c = produce(m); dt = time.time() - t
    print(json.dumps({**stats(c), "producer_s": round(dt, 3)}))
    print(lean_cert(c))
