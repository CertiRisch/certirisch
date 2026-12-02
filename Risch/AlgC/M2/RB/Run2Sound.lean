import Risch.AlgC.M2.RB.RatBranch
import Risch.AlgC.M2.RB.RBIntegral
import Risch.AlgC.M2.RB.RBNotElemFinal
import Risch.AlgC.M2.RB.Solve2Sound

/-!
# ADR 0058 part B, B5 (for M2-S1): `integrateM2`'s answers hold

`integrateM2_sound`, the `sound` field of M2-S1, by `integrateM2`'s branches:

* residue-free upper part: `solveRest2` with no extra blocks (`solveRest2_holds`; its
  `notElementary` is M1's `notElem_upper`);
* rational upper residues: where `ratCert` answers the input is in `S1` (`S1_of_ratCert`) and the branch
  is part A's `resBranchA`, sound by `completeOn_A` (its answers have `μ = z`, so `toR2` keeps them);
  otherwise `ratBranchB2_holds`, `ratBranchA2_holds`;
* irrational upper residues: `rbBranch2_integral`, `rbBranch2_notElem`.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

lemma resBranchA_mu {inp J : AlgInput} {hS : superM1 J.C = true} {a : AlgAntider}
    (h : resBranchA inp J hS = .integral a) : a.μ = pX := by
  unfold resBranchA at h
  split at h
  · exact resBranch_mu h
  · exact resBranchRA_mu h

/-- Where the input is in `S1`, part A's run is its residue branch (not residue-free). -/
lemma integrateA_eq_resBranchA {inp : AlgInput} (hS : superM1 inp.C = true) (h1 : S1 inp)
    (hmono : ¬ isMonoZ (resPoly (upper (red inp))) = true) :
    integrateA inp = resBranchA inp (red inp) hS := by
  obtain ⟨-, hd, hrr⟩ := h1
  have hrat : resRational inp = true := by simpa using (resRational_iff inp hS hd).2 hrr
  unfold integrateA
  rw [dif_pos hS, if_neg hd, hrat]
  simp only [Bool.true_eq_false, if_false]
  rw [if_neg hmono]

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma toR2_resBranchA_holds {inp J : AlgInput} {hSJ : superM1 J.C = true}
    (heq : integrateA inp = resBranchA inp J hSJ) (R : AlgReal inp Ck L) :
    (toR2 (resBranchA inp J hSJ)).Holds R := by
  rw [toR2_holds R _ fun a ha => resBranchA_mu ha, ← heq]
  exact completeOn_A.sound inp Ck L R

/-- **M2-S1, `sound`: `integrateM2`'s answers hold.** -/
theorem integrateM2_sound (inp : AlgInput) (R : AlgReal inp Ck L) : (integrateM2 inp).Holds R := by
  unfold integrateM2
  split_ifs with hS hd hmono
  · trivial
  · have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := hd
    rcases h : solveRest2 inp (red inp) [] with a | _ | w
    · obtain ⟨hv, l, hl, hlb, hlr, hg⟩ := solveRest2_holds hS' hd' [] a h R.toRed
      rw [List.append_nil] at hl
      refine ⟨hl ▸ hlb, hv, hl ▸ hlr, ?_⟩
      rw [hl, ← gVal_red hS R]
      exact hg
    · obtain ⟨lam, hl⟩ := solveRest2_notElem_incons h
      show ¬ HasElementaryIntegralAnyConstants L R.gVal
      rw [← gVal_red hS R]
      exact notElem_upper hS' hd' (length_red inp) hmono lam hl R.toRed
    · trivial
  · unfold resBranch2
    split_ifs with hU
    · unfold ratBranch2
      split
      · rename_i c hc
        have h1 := S1_of_ratCert inp hS hd hc hU
        exact toR2_resBranchA_holds (integrateA_eq_resBranchA hS h1 hmono) R
      · split
        · exact ratBranchB2_holds hS hd hU R
        · exact ratBranchA2_holds hS hd hU R
    · have hR : isMonoZ (resPoly (upper (red (red inp)))) = false := by
        rw [red_red]; simpa using hmono
      rcases h : rbBranch2 inp (red inp) with a | _ | w
      · exact rbBranch2_integral inp ⟨hS, hd⟩ hR a h R
      · refine rbBranch2_notElem inp ⟨hS, hd⟩ hR ?_ h R
        have hS' : superM1 (red inp).C = true := hS
        have hd' : (red inp).den ≠ 0 := hd
        obtain ⟨-, hspec⟩ := resFactors_spec (red inp) hS' hd' hR
        simp only [List.all_eq_true, beq_iff_eq, not_forall] at hU
        obtain ⟨fe, hfe, hne⟩ := hU
        refine ⟨fe.1, ?_, ?_⟩
        · rw [resFactors_eq, red_red]; exact List.mem_map_of_mem hfe
        · have hmem : fe.1 ∈ resFactors (red inp) := by
            rw [resFactors_eq, red_red]; exact List.mem_map_of_mem hfe
          have := (hspec _ hmem).2.2.1
          omega
      · trivial
  · trivial

end Risch.AlgC.M2
