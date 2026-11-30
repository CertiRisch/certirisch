"""Run the specialization-certificate spike: families, failure surveys, controls, forgeries.
Exit code 0 iff every expectation holds."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import sympy as sp
from speccert import Family, check, produce, check_torsion_witness, generic_mul, mul, vp, X

x = X
fails = []
def expect(cond, what):
    print(('  ok   ' if cond else '  FAIL ') + what)
    if not cond: fails.append(what)

FA = Family('FA: y^2 = t^3 - t + x^2, Q = (1, x)', -1, x**2, 1, x)
FB = Family('FB: y^2 = t^3 + (x-1)t + x^2, Q = (0, x)', x - 1, x**2, 0, x)
FT = Family('FT: y^2 = t^3 + x^2, Q = (0, x)  [generically 3-torsion]', 0, x**2, 0, x)
FBAD = Family('FBAD: y^2 = t^3 + (x-14)t + 16, Q = (0, 4)  [bad fibre at x = 2]', x - 14, 16, 0, 4)
lam = 1 / x; t2 = sp.cancel(lam**2 - 2); y2 = sp.cancel(lam * (1 - t2) - x)
FA2 = Family('FA2: FA with the point 2Q (denominators vanish at x = 0)', -1, x**2, t2, y2)
FANC = Family('FANC: FA with Q written non-canonically ((x-1)/(x-1), x(x-1)/(x-1))', -1, x**2,
              (x - 1) / (x - 1), x * (x - 1) / (x - 1))
FOFF = Family('FOFF: FA with Q perturbed off the curve, (1, x + 1)', -1, x**2, 1, x + 1)

print('== 1. Producer and failure survey (x0 of height <= 4) ==')
results = {}
for fam in (FA, FB, FT, FBAD, FA2):
    cert, log = produce(fam, H=4)
    results[fam.name] = cert
    print(f'\n{fam.name}\n  first certificate: {cert}')
    for x0, why in log:
        if not why.startswith('certificate'):
            print(f'    x0 = {str(x0):>5}: {why}')
    n_ok = sum(1 for _, w in log if w.startswith('certificate'))
    print(f'    ({n_ok} of {len(log)} x0 give a certificate)')

print('\n== 2. Expectations ==')
expect(results[FA.name] is not None, 'FA: Q certified non-torsion over Q(x) (some x0)')
expect(results[FB.name] is not None, 'FB: Q certified non-torsion over Q(x) (some x0)')
expect(results[FT.name] is None, 'FT (generic torsion): no certificate at any x0 (negative control)')
expect(check_torsion_witness(FT, 3), 'FT: torsion witness n = 3 checks over Q(x) (3Q = O)')
expect(not check_torsion_witness(FT, 2), 'FT: n = 2 is rejected (2Q != O)')
expect(not any(check_torsion_witness(FA, n) for n in range(1, 13)), 'FA: no n <= 12 with nQ = O over Q(x)')
# specialization failures: generically non-torsion, torsion at a specific x0
_, logA = produce(FA, H=4); _, logB = produce(FB, H=4)
dA = dict(logA); dB = dict(logB)
expect(dA[Fr(0)] == 'specialization torsion, order 2', 'FA at x0 = 0: Q0 = (1, 0) has order 2 although Q is non-torsion')
expect(dB[Fr(0)] == 'specialization torsion, order 2', 'FB at x0 = 0: Q0 = (0, 0) has order 2')
expect(dB[Fr(1)] == 'specialization torsion, order 3', 'FB at x0 = 1: Q0 = (0, 1) on y^2 = t^3 + 1 has order 3')
_, logT = produce(FT, H=4)
orders = {w for _, w in logT if 'torsion' in w}
expect(orders == {'specialization torsion, order 3'},
       'FT: every admissible x0 gives order exactly 3 (consistent with injectivity on torsion, unproved)')

print('\n== 3. Honest-input controls ==')
c = results[FA.name]
expect(check(FA, c)[0], f'FA certificate {c} accepted')
cnc = (1, 1, *[cc for cc in produce(FANC, H=1)[0][2:]]) if produce(FANC, H=1)[0] else None
ok_nc = any(check(FANC, (1, 1, p, m))[0] for p in (3, 5, 7, 11, 13) for m in range(1, 40))
expect(ok_nc, 'FANC (non-canonical but correct encoding) accepted at x0 = 1 after normalization')

print('\n== 4. Forgeries and perturbations (each must be rejected) ==')
def reject(fam, cert, what):
    acc, why = check(fam, cert)
    expect(not acc, f'{what}: rejected ({why})')

# (a) x0 where the specialization is torsion: sweep every p, m in range
sweep = [(0, 1, p, m) for p in (3, 5, 7, 11, 13, 17) for m in range(1, 60)]
expect(not any(check(FA, s)[0] for s in sweep), 'FA, x0 = 0 (torsion fibre): all 354 (p, m) rejected')
sweepB = [(1, 1, p, m) for p in (3, 5, 7, 11, 13, 17) for m in range(1, 60)]
expect(not any(check(FB, s)[0] for s in sweepB), 'FB, x0 = 1 (order-3 fibre): all 354 (p, m) rejected')
# (b) generic torsion: every x0 in range, every p, m
sweepT = [(n, d, p, m) for (n, d) in ((1, 1), (2, 1), (1, 2), (-3, 2), (5, 3)) for p in (3, 5, 7, 11) for m in range(1, 40)]
expect(not any(check(FT, s)[0] for s in sweepT), f'FT (generic torsion): all {len(sweepT)} (x0, p, m) rejected')
# (c) degenerate data: bad fibre. Find a (p, m) that WOULD pass the valuation test there.
a0, b0, Q0 = Fr(-12), Fr(16), (Fr(0), Fr(4))
would = [(p, m) for p in (3, 5, 7, 11, 13) for m in range(1, 30)
         if (lambda R: R is not None and R[0] != 0 and vp(R[0], p) < 0)(mul(m, Q0, a0))]
print(f'    (on the singular fibre x0 = 2, {len(would)} (p, m) pass the valuation test alone, e.g. {would[:2]})')
if would:
    reject(FBAD, (2, 1, *would[0]), 'FBAD at the singular fibre x0 = 2 with a (p, m) passing the valuation test')
# (d) the point's denominator vanishes at x0
reject(FA2, (0, 1, 3, 5), 'FA2 at x0 = 0 (2Q does not specialize)')
# (e) Q off the curve (problem data inconsistent)
reject(FOFF, c, 'FOFF with FA\'s certificate')
# (f) p = 2 / composite p, with the valuation condition true
for p in (2, 9, 15):
    hit = next(((1, 1, p, m) for m in range(1, 60)
                if (lambda R: R is not None and R[0] != 0 and vp(R[0], 3 if p in (9, 15) else 2) < 0)(mul(m, (Fr(1), Fr(1)), Fr(-1)))), None)
    if hit: reject(FA, hit, f'FA with p = {p} (valuation condition holds at {3 if p in (9, 15) else 2})')
# (g) m <= 0, malformed, zero denominator, non-integer fields
reject(FA, (c[0], c[1], c[2], 0), 'm = 0')
reject(FA, (c[0], c[1], c[2], -c[3]), 'm negative')
reject(FA, (1, 0, c[2], c[3]), 'x0 with denominator 0')
reject(FA, (c[0], c[1], c[2]), 'malformed (3 fields)')
reject(FA, (c[0], c[1], float(c[2]), c[3]), 'non-integer p')
# (h) honest perturbation: m off by one (m*Q0 p-integral)
reject(FA, (c[0], c[1], c[2], c[3] + 1), 'm + 1 (honest perturbation)')
# (i) a valid certificate of one family presented for the generic-torsion family
reject(FT, c, 'FA\'s certificate presented for FT')

print(f'\n{"ALL OK" if not fails else f"{len(fails)} FAILURE(S)"}')
sys.exit(1 if fails else 0)
