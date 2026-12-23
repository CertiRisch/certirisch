import Risch.GK.C6c7.TestData

/-! ## S-K3 (a): `integrateMCcK` over `ℚ(√2)` at genus 0 — C4b, the rational branch, the root-block (mixed) branch

`K2 = ℚ(√2) = NF (z² − 2)`, power basis `1, √2`; `y² = x`. Each input's route (`routeK`: accepted, genus, `resZeroC`,
`resRatC`) is guarded, so the guard names the branch the run takes; each answer is compared with one specific value.
- (A0) `√2·dx/y` (zero residues ↦ C4b): `integral`, `v = 2√2·y`, no blocks.
- (I1) `√2·dx/x` (every residue in `K` ↦ `ratBranchC0K`): `integral`, `2√2·log y` (`Test/Adr65GKRat.lean`'s data).
- (M0) `√2·dx/x + 6·dx/(x² − 3)` (residues `∓√2 ∈ K∖ℚ` on linear factors and `±√3` on `z² − 3` ↦ `rbBranchC0K`, the
  `K`-residues folded into the nonlinear block, decision 6): `integral` (`Test/Adr65GKMixed.lean`'s data).
- (I1u) rule 9d: I1 unreduced (`t·F` added, `t = 1 + x`, so `num.length = 3 > n`): the same answer as I1.
-/

namespace Adr65DK2T
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField Risch.GK.C6c7.T

def Cy2 : Curve K2 := ⟨2, [pK [0, -1], 0]⟩
def A0 : AlgInputK K2 := ⟨Cy2, [0, pK [r2]], pK [0, 1]⟩
def I1 : AlgInputK K2 := ⟨Cy2, [pK [r2]], pK [0, 1]⟩
def M0 : AlgInputK K2 := ⟨Cy2, [pK [-3 * r2, 6, r2]], pK [0, -3, 0, 1]⟩
def I1u : AlgInputK K2 := ⟨Cy2, [pK [r2] + pK [1, 1] * pK [0, -1], 0, pK [1, 1]], pK [0, 1]⟩

#guard routeK A0 == some (true, 0, true, true)
#guard outK (integrateMCcK A0) == some ([[[[0, 0]]], [[[0, 0]], [[0, 2]]]], [])

#guard routeK I1 == some (true, 0, false, true)
#guard outK (integrateMCcK I1) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[0, 0], [1, 0]], [([[0, 2]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]]))])])

#guard routeK M0 == some (true, 0, false, false)
#guard outK (integrateMCcK M0) == some ([[[[0, 0]]], [[[0, 0]]]],
  [([[-3, 0], [0, 0], [1, 0]],
    [([[1/2, 0]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]])),
     ([[0, 1]], ([[[[0, 0]]], [[[1, 0]]]], [[[1, 0]]])),
     ([[0, 0], [1/2, 0]], ([[[[0, 0], [-1, 0]], [[1, 0]]], [[[0, 0]]]], [[[0, 0], [1, 0]], [[1, 0]]])),
     ([[0, 0], [0, 1/2]], ([[[[1, 0]]], [[[0, 0]]]], [[[1, 0]]]))])])

#guard I1u.num.length > I1u.C.n
#guard routeK I1u == some (true, 0, false, true)
#guard outK (integrateMCcK I1u) == outK (integrateMCcK I1)

end Adr65DK2T
