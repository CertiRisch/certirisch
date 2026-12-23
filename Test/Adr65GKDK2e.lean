import Risch.GK.C6c7.TestData

/-! ## S-K3 (e): `integrateMCcK` over `ℚ(i)` at genus 1 — C4b and the rational branch

`y² = x³ − 2` over `ℚ(i)`. (G3) `5i·dx/((x − 3)·y)` (residues `±i` ↦ `ratBranchC1Ks`): `notElementary` (the
`i`-coordinate divisor `(3, 5) − (3, −5)` is non-torsion). (G4) `i·dx/y` (C4b): `notElementary`.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cmi : Curve Ki := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def G3 : AlgInputK Ki := ⟨Cmi, [0, pK [5 * ii]], pK [-3, 1] * pK [-2, 0, 0, 1]⟩
def G4 : AlgInputK Ki := ⟨Cmi, [0, pK [ii]], pK [-2, 0, 0, 1]⟩

#guard routeK G3 == some (true, 1, false, true)
#guard kindK (integrateMCcK G3) == 1
#guard routeK G4 == some (true, 1, true, true)
#guard kindK (integrateMCcK G4) == 1

end Adr65DK2T
