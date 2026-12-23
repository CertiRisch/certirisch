import Risch.GK.C6c7.TestData

/-! ## S-K3 (b): `integrateMCcK` over `ℚ(√2)` at genus 1 — C4b and the rational branch (base point by `baseSearchK`)

`y² = x³ − 2` (genus 1). (B0) `√2·dx/y` (zero residues ↦ C4b; a holomorphic differential): `notElementary`.
(B1) `d(√2·y) = 3√2·x²·dx/(2y)` (C4b): `integral` (`v = √2·y`, written over the denominator). (I2) `5√2·dx/((x − 3)·y)` (residues `±5√2/5 = ±√2` at `(3, ±5)`, in `K` ↦ `ratBranchC1Ks`): `notElementary` (the
`√2`-coordinate divisor `(3, 5) − (3, −5)` is non-torsion). (I4) `√2·dx/x` ↦ `integral`, `√2·log x`, the data of
`Test/Adr65GKRat.lean` (there at the hand-given base point `(3, 5)`; here at the search's).
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cm2 : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def B0 : AlgInputK K2 := ⟨Cm2, [0, pK [r2]], pK [-2, 0, 0, 1]⟩
def B1 : AlgInputK K2 := ⟨Cm2, [0, pK [0, 0, 3 * r2]], pK [-4, 0, 0, 2]⟩
def I2 (c : K2) : AlgInputK K2 := ⟨Cm2, [0, pK [c]], pK [-3, 1] * pK [-2, 0, 0, 1]⟩
def I4 : AlgInputK K2 := ⟨Cm2, [pK [r2], 0], pK [0, 1]⟩

#guard routeK B0 == some (true, 1, true, true)
#guard kindK (integrateMCcK B0) == 1
#guard routeK B1 == some (true, 1, true, true)
#guard outK (integrateMCcK B1) == some ([[[[0, 0]]],
  [[[0, -8]], [[0, 0]], [[0, 0]], [[0, 12]], [[0, 0]], [[0, 0]], [[0, -6]], [[0, 0]], [[0, 0]], [[0, 1]]]], [])

#guard routeK (I2 (5 * r2)) == some (true, 1, false, true)
#guard kindK (integrateMCcK (I2 (5 * r2))) == 1

#guard routeK I4 == some (true, 1, false, true)
#guard outK (integrateMCcK I4) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 1]], ([[[[0, 0]], [[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

end Adr65DK2T
