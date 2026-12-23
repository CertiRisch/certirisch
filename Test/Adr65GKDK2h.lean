import Risch.GK.C6c7.TestData

/-! ## S-K3 (h): `integrateMCcK` over `ℚ(√2)` at genus 1 — an `integral` answer through the root-block branch

`y² = x³ − 2`, (T1) `dx/(x·y) = y/(x·(x³ − 2))·dx` (lead, 2026-12-22: a torsion divisor on `y² = x³ − 2`). Its
residues are `±√−2/2 ∉ ℚ(√2)` at the points `(0, ±√−2)`, which are flexes, so `3`-torsion: `3·((0, √−2) − (0, −√−2))`
is the divisor of `(y − √−2)/(y + √−2)`. The residue polynomial `z² + 1/2` is nonlinear over `K` ↦ `rbBranchC1K`,
whose factor run finds the order and answers `integral`, with the log term's coefficient `1/6`. The route is guarded,
then the answer is compared with one specific value.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cm2h : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def T1 : AlgInputK K2 := ⟨Cm2h, [0, pK [1]], pK [0, 1] * pK [-2, 0, 0, 1]⟩

#guard routeK T1 == some (true, 1, false, false)
#guard outK (integrateMCcK T1) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[1/2, 0], [0, 0], [1, 0]],
    [([[0, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])),
     ([[0, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])),
     ([[0, 0], [1/6, 0]], ([[[[0, 0], [2, 0]], [[0, 0]], [[0, 0]], [[0, 0], [-1/2, 0]]], [[[1, 0]]]],
       [[[0, 0]], [[0, 0]], [[0, 0]], [[1, 0]]])),
     ([[0, 0], [0, 1/6]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

end Adr65DK2T
