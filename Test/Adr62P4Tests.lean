import Risch.AlgC.M4.P4.ResPoly

/-!
# ADR 0062 P4: honest and negative controls for the residue polynomials

On the Fermat cubic `y³ + x³ − 1` (`β³ = −1` at infinity) and on `y³ + xy + x³ − 1`, values checked by hand and (the
branch coefficient `c₃` on the second curve, and `ρ(xy) = −c₃`) independently in sympy
(`~/scratch/adr62/p4/ser_check.py`):
- `1/x`: three residues `1` over `x = 0`, three `−1` at infinity (the residue theorem's sum `0`);
- `1/(x − 1)`: one ramified point `(1, 0)` with `e = 3`; the root `1` of `R_fin` with multiplicity `3` (decision 3′:
  roots are `a(P)`, the residue is `3·1`);
- `y′ = −x²y/(x³ − 1)`: residue-free;
- the branch at infinity and `ρ` for `y/x²`, `y²/x³`, `xy`.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4

namespace Risch.AlgC.M4.P4.Tests

def C3 : Curve := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩
def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩

/-! ### The branch at infinity and `ρ` -/

-- Fermat: `Y = β − (β/3)t³ + …`
#guard infSerP C3 3 == [pX, 0, 0, pC (-1/3) * pX]
-- `y³ + xy + x³ − 1`: `c₁ = β²/3`, `c₃ = −26β/81` (sympy)
#guard infSerP C5 3 == [pX, pC (1/3) * pX ^ 2, 0, pC (-26/81) * pX]
#guard rhoP C3 (hermP C3 ⟨[1, 0, 0], pXK⟩).r == pC (-1)
#guard rhoP C3 (hermP C3 ⟨[0, 1, 0], pXK ^ 2⟩).r == -pX
#guard rhoP C3 (hermP C3 ⟨[0, 0, 1], pXK ^ 3⟩).r == -(pX ^ 2)
#guard rhoP C5 (hermP C5 ⟨[0, pXK, 0], 1⟩).r == pC (26/81) * pX
-- `x²y/(x − 2)`: precision `K = 3` and `V = x⁴ − 2x³ − x + 2` not palindromic, so the reversal `Ṽ` matters (the
-- mutation run's R15); residue `−(23/3)β` at each place over infinity (sympy, `~/scratch/adr62/p4/res_check2.py`)
#guard rhoP C3 (hermP C3 ⟨[0, pXK ^ 2, 0], pXK - 2⟩).r == pC (-23/3) * pX
#guard rhoP C3 (hermP C3 ⟨[0, pXK ^ 2, 0], pXK - 2⟩).r != pC (-8) * pX
-- negative: the wrong sign / the wrong power
#guard rhoP C3 (hermP C3 ⟨[0, 1, 0], pXK ^ 2⟩).r != pX
#guard infSerP C5 3 != [pX, pC (1/3) * pX ^ 2, 0, pC (26/81) * pX]

/-! ### The residue polynomials and the routing tests -/

def i1 : AlgInput := ⟨C3, [1], pXK⟩
def i2 : AlgInput := ⟨C3, [1], pXK - 1⟩
def i3 : AlgInput := ⟨C3, [0, -(pXK ^ 2)], pXK ^ 3 - 1⟩
def i4 : AlgInput := ⟨C3, [0, 1], pXK ^ 2⟩

#guard resFinP i1 == pX ^ 9 * (pX - 1) ^ 3
#guard resInfP i1 == (pX + 1) ^ 3
#guard resFinP i2 == pX ^ 6 * (pX - 1) ^ 3
#guard resInfP i2 == (pX + 1) ^ 3
#guard resFinP i3 == pX ^ 9
#guard resInfP i3 == pX ^ 3
#guard resZeroP i3
#guard !resZeroP i1
#guard resRatP i1
#guard resRatP i2
-- `y/x²`: residues at infinity `−β`, irrational: not rational
#guard resInfP i4 == pX ^ 3 - 1
#guard !resRatP i4
#guard !resZeroP i4

end Risch.AlgC.M4.P4.Tests
