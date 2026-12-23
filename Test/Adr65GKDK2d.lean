import Risch.GK.C6c7.TestData

/-! ## S-K3 (d): `integrateMCcK` over `ℚ(i)` at genus 0 — the rational and root-block branches

`Ki = ℚ(i) = NF (z² + 1)`; `y² = x`. (G1) `i·dx/x` ↦ `ratBranchC0K`: `integral`, `2i·log y`. (G2) `6·dx/(x² − 3)`
(`z² − 3` irreducible over `ℚ(i)` ↦ `rbBranchC0K`): `integral`, one block over `z² − 3`.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cyi : Curve Ki := ⟨2, [pK [0, -1], 0]⟩
def G1 : AlgInputK Ki := ⟨Cyi, [pK [ii]], pK [0, 1]⟩
def G2 : AlgInputK Ki := ⟨Cyi, [pK [6]], pK [-3, 0, 1]⟩

#guard routeK G1 == some (true, 0, false, true)
#guard outK (integrateMCcK G1) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 2]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]]))])])

#guard routeK G2 == some (true, 0, false, false)
#guard outK (integrateMCcK G2) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[-3, 0], [0, 0], [1, 0]],
    [([[0, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])), ([[0, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])),
     ([[0, 0], [1/2, 0]], ([[[[0, 0], [-1, 0]], [[1, 0]]], [[[0, 0]]]], [[[0, 0], [1, 0]], [[1, 0]]])),
     ([[0, 0], [0, 1/2]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

end Adr65DK2T
