"""Self-test for prod.bezout_pair (ADR 0029's producer; the ADR 0032 draft's fix, 2026-11-15).

The reproducing case: y^3 = x^4 + 2 at infinity, where the Smith data's g_i = t/2 is a non-monic
associate of gcd(p, d_i) = t. Before the fix the pair was dropped and checkMaxAt refused the
certificate. Run: ~/venvs/risch/bin/python -I scripts/gc/test_bezout_pair.py (exit 0 on success).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prod  # noqa: E402
from prod import A, sp, x  # noqa: E402

fails = []
t = A.from_sympy(x)
p = t
d = A.from_sympy(x / 2 + x ** 5)
g = A.from_sympy(x / 2)

# the reproducing case: the pair must satisfy al*p + be*d = g
al, be = prod.bezout_pair(p, d, g)
if al * p + be * d != g:
    fails.append(f"reproducing case: al*p + be*d = {al * p + be * d} != g = {g}")

# the monic case still works
al, be = prod.bezout_pair(p, d, t)
if al * p + be * d != t:
    fails.append("monic g_i: identity fails")

# negative controls: g_i not an associate of the gcd (here 1 and t^2) gets no pair, and the
# identity then fails, as checkMaxAt must refuse
for bad in (A.one, t * t):
    al, be = prod.bezout_pair(p, d, bad)
    if al * p + be * d == bad:
        fails.append(f"negative control g_i = {bad}: a pair was produced")

# end to end: the local certificate of y^3 = x^4 + 2's curve at infinity has every (c3) pair right
finf = sp.sympify("y**3 - x**2 - 2*x**6", locals={"x": x})
Ci = prod.MC.Curve(finf, "pic2Inf")
Bi = prod.local_basis(Ci, x)
orig = sp.sqf_part
sp.sqf_part = lambda e, *a, **k: x
try:
    Bn, data = prod.MC.round2_step(Ci, Bi)
finally:
    sp.sqf_part = orig
pA = data["pA"]
for i in range(Ci.n):
    Dii, gi = data["D"][i][i], data["gs"][i]
    al, be = prod.bezout_pair(pA, Dii, gi)
    if al * pA + be * Dii != gi:
        fails.append(f"end to end: index {i}")

if fails:
    print("bezout_pair self-test FAILED:\n  " + "\n  ".join(fails))
    sys.exit(1)
print("bezout_pair self-test passed (reproducing case, monic case, 2 negative controls, end to end)")
