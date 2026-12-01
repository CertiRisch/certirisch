import Risch.AlgC.M2.RB.Run2
import Risch.AlgC.M1.ResRational
import Risch.AlgC.M1.RunRat

/-!
# ADR 0058 part B, B4: M2-S13 `integrateM2_eq` (conservativity)

On `S1` (rational residues, with or without a base point) milestone 2's run is part A's: the
residue-free branch is `solveRest2`, which is `solveRest` where `ratCert` answers (it does on `S1`,
`ratCert_isSome`); the residue branch's rational path is `resBranchA` where `ratCert` answers.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.AlgC.M1

lemma addBlocks_nil {inp : AlgInput} (r : AlgResult2 inp) : addBlocks r [] = r := by
  cases r with
  | integral a => simp [addBlocks]
  | notElementary => rfl
  | refused w => rfl

/-- **M2-S13 (new; conservativity, v1's owed text).** On `S1` (rational residues, with or without a
base point), milestone 2's run is part A's. -/
theorem integrateM2_eq (inp : AlgInput) (h : S1 inp) : integrateM2 inp = toR2 (integrateA inp) := by
  obtain ⟨hS, hd, hrr⟩ := h
  have hrat : resRational inp = true := by simpa using (resRational_iff inp hS hd).2 hrr
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.1 (ratCert_isSome inp hd hrat)
  have hlin : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true := by
    simp only [resRational, Bool.and_eq_true] at hrat; exact hrat.2
  unfold integrateM2 integrateA
  rw [dif_pos hS, dif_pos hS, if_neg hd, if_neg hd, hrat]
  simp only [Bool.true_eq_false, if_false]
  split_ifs with hm
  · unfold solveRest2; rw [hrc]; exact addBlocks_nil _
  · unfold resBranch2; rw [if_pos hlin]; unfold ratBranch2; rw [hrc]

end Risch.AlgC.M2
