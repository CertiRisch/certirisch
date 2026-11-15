"""All rational x0 at which a generically non-torsion Q specializes to torsion, found exactly:
for n <= 12 (Mazur's bound over Q), the x0 where nQ0 = O are rational roots of the numerator of
1/t(nQ) (n >= 2: nQ0 = O iff t(nQ) has a pole at x0, on a good fibre where Q specializes)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from speccert import Family, generic_mul, X
x = X
fams = [Family('FA', -1, x**2, 1, x), Family('FB', x - 1, x**2, 0, x)]
for fam in fams:
    found = {}
    for n in range(2, 13):
        R = generic_mul(n, fam)
        assert R is not None, 'generic torsion'
        den = sp.fraction(sp.cancel(R[0]))[1]
        for r in sp.Poly(den, x, domain='QQ').ground_roots():
            if fam.disc().eval(r) != 0:
                found.setdefault(r, []).append(n)
    bad = [r for r in sp.Poly(fam.disc(), x, domain='QQ').ground_roots()]
    print(f'{fam.name}: torsion fibres x0 -> n with nQ0 = O: {found}; rational bad fibres: {bad}')
