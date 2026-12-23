import Risch.GK.C6c7.TestData

/-! ## S-K3 (c): `integrateMCcK` over `ℚ(√2)` at genus 1 — the root-block branch

`y² = x³ − 2`, (M2) `6·dx/((x − 2)·y)`: residues `±√6` on `z² − 6` (nonlinear over `K` ↦ `rbBranchC1K`); the factor's
run answers `ok` with `N = 3` (`Test/Adr65GKMixed1.lean`), the tail finds the holomorphic remainder: `notElementary`.
(The mixed genus-≥1 input M1, where the `√2` coordinate decides, takes 347 s and stays in scratch until tuning.)
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cm2c : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def M2 : AlgInputK K2 := ⟨Cm2c, [0, pK [6]], pK [-2, 1] * pK [-2, 0, 0, 1]⟩

#guard routeK M2 == some (true, 1, false, false)
#guard kindK (integrateMCcK M2) == 1

end Adr65DK2T
