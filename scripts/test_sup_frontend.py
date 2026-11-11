"""ADR 0019 S4: self-tests of scripts/sup_frontend.py, with negative controls (rule 9).

Usage: ~/venvs/risch/bin/python -I scripts/test_sup_frontend.py

The front end and the producer are untrusted (Lean decides every answer); these tests guard the
front end's translation (rule 3) and the producer's witnesses. Exits 1 on any failure.
- expected answers on the prototype's cases (honest inputs, every exit);
- negative controls: a tampered translation fails the rule-3 cross-check; a perturbed
  inconsistency vector fails its own conditions; decision 2 refuses a radicand with a
  denominator; n = 2 and genus 0 are refused.
"""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import sympy as sp  # noqa: E402
import sup_frontend as S  # noqa: E402

x = S.x
bad = 0


def chk(name, got, want):
    global bad
    ok = got == want
    print(("ok   " if ok else "FAIL ") + f"{name}: {got!r} (want {want!r})")
    bad += not ok


def answer(s):
    f = sp.sympify(s)
    try:
        tr = S.translate(f)
        S.crosscheck(f, tr)
        return S.certify(tr)["expected"]
    except S.Refuse as r:
        return "refuse: " + str(r).split(" (")[0]


def lam_ok(c, T, n, k, lam):
    """The inconsistency vector's conditions, as `checkLinK` reads them (independently)."""
    d = int(sp.degree(T, x))
    M = int(sp.degree(c, x)) + 1 - d if c != 0 else -1
    ev = lambda p: sum(l * (S.coeffs(p) + [0] * 99)[i] for i, l in enumerate(lam))  # noqa: E731
    cols = [sp.expand(n * T * sp.diff(x ** j, x) + k * sp.diff(T, x) * x ** j) for j in range(M + 1)]
    return all(ev(p) == 0 for p in cols) and ev(sp.expand(n * c)) != 0


# honest inputs, every exit
cases = [
    ("x**2/(2+3*x**2)**(1/4)", "notElementary 3"),          # Rubi 1.1.2.2:1181 (path test)
    ("1/(2+3*x**2)**(1/4)", "notElementary 3"),             # Rubi 1.1.2.2:1182 (path test)
    ("(3+x)/(x**2+6*x)**(1/3)", "integral"),               # Rubi 1.3.2:1691 (path test)
    ("x**2*(x**3+1)**(1/3)", "integral"),                  # (x^3+1)^(4/3)/4
    ("x**2/(x**3+1)**(2/3)", "integral"),                  # (y)' = x^2/y^2
    ("1/(x**3+1)**(2/3)", "refused Risch.Super.SupRefuse.residueAtInfinity"),  # 3 | 2*3
    ("(x**3+1)**(1/3)", "refused Risch.Super.SupRefuse.residueAtInfinity"),   # 3 | 1*3
    ("1/(x**3+1)**(1/3)", "refused Risch.Super.SupRefuse.residueAtInfinity"), # elementary (logs)
    ("x*(2+3*x**2)**(-1/4)", "integral"),
    ("(1 + 4*x**2/(3*(x**2+1)))*(x**2+1)**(2/3)", "integral"),   # (x y^2)' on y^3 = x^2 + 1
    ("1/(x*(x**3+1)**(1/3))", "refuse: no Hermite part in component 2"),
    ("1/(6+9*x**2)**(1/4)", "notElementary 3"),             # content 3: T = 9x^2 + 6 kept
    ("x**2*(2*x**3+2)**(1/3)", "integral"),                 # content 2 (no rational cube root)
    ("1/(-2-3*x**2)**(1/4)", "notElementary 3"),            # negative on the real line: complex points
]
for s, want in cases:
    chk("answer " + s, answer(s), want)

# negative controls: refusals of the front end
chk("decision 2: (1+1/x^2)^(1/3)/x^3", answer("(1+1/x**2)**(1/3)/x**3"),
    "refuse: radicand with a denominator")
chk("n = 2 refused", answer("1/sqrt(x**3+1)"), "refuse: n = 2")
chk("genus 0 refused", answer("x**(1/3)"), "refuse: genus 0")

# negative control: a tampered translation fails rule 3
f = sp.sympify("x**2/(2+3*x**2)**(1/4)")
tr = S.translate(f)
tr2 = dict(tr, a=[a * (2 if k == 3 else 1) for k, a in enumerate(tr["a"])])
try:
    S.crosscheck(f, tr2)
    chk("tampered translation rejected by rule 3", False, True)
except S.Refuse:
    chk("tampered translation rejected by rule 3", True, True)
chk("honest translation passes rule 3", S.crosscheck(f, tr) >= 4, True)
# odd n with a negative T at the sample points (the real root)
f = sp.sympify("x**2/((1 - x**2)**(1/3)*(3 + x**2)**2)")
tr = S.translate(f)
chk("negative T, odd n: rule 3 passes", S.crosscheck(f, tr) >= 4, True)
tr2 = dict(tr, a=[-a for a in tr["a"]])
try:
    S.crosscheck(f, tr2)
    chk("negative T, odd n: sign-flipped translation rejected", False, True)
except S.Refuse:
    chk("negative T, odd n: sign-flipped translation rejected", True, True)

# negative control: complex sample points still reject a tampered translation
f = sp.sympify("x**2/(-2-3*x**2)**(1/4)")
tr = S.translate(f)
chk("complex points: honest translation passes", S.crosscheck(f, tr) >= 4, True)
tr2 = dict(tr, a=[a * (sp.Rational(8, 7) if k == 3 else 1) for k, a in enumerate(tr["a"])])
try:
    S.crosscheck(f, tr2)
    chk("complex points: tampered translation rejected", False, True)
except S.Refuse:
    chk("complex points: tampered translation rejected", True, True)

# the producer's inconsistency vector, checked independently; a perturbed one fails
T = 3 * x ** 2 + 2
c = S.crK(x ** 2 / T, sp.Integer(0), T, 4, 3)
kind, lam = S.lin(c, T, 4, 3)
chk("lin gives incons", kind, "incons")
chk("lam satisfies checkLinK's conditions", lam_ok(c, T, 4, 3, lam), True)
chk("perturbed lam fails", lam_ok(c, T, 4, 3, [lam[0] + 1] + lam[1:]), False)
chk("zero lam fails", lam_ok(c, T, 4, 3, [0] * len(lam)), False)

print(f"{bad} failures")
sys.exit(1 if bad else 0)
