import Risch.AlgC.M4.P8.RbBranchSoundP
import Risch.AlgC.M4.P8.RbBranchTotP
import Risch.AlgC.M4.P7.CompleteM41

/-!
# ADR 0062 T2 `completeOn_M4 : CompleteOn2 S4 integrateM4` (milestone 4's completeness)

`integrateM4` (P8-D8) sends class P inputs with `den ≠ 0` to P5's `residueFreeP` (residue-free), P7's `ratBranchP`
(rational residues) or `rbBranchP` (otherwise), and every other input to `integrateM3`. Soundness is P5-S2, P7-S7,
P8-S4 and `completeOn_M3`'s; totality on `S4 = S3 ∨ (ClassP ∧ den ≠ 0)` is P5's, P7-S8, P8-S5 and
`completeOn_M3`'s. P8-S4's nonlinear factor comes from `resRatP = false` (`exists_nonlinear_of_resRatP`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P7

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- A factor of `resFinP` or `resInfP` of degree `≠ 1` gives a nonlinear factor of the joined list. -/
theorem exists_nonlinear_of_resRatP (inp : AlgInput) (h : P4.resRatP inp = false) :
    ∃ Ri ∈ resFactorsP inp, 2 ≤ Ri.natDegree := by
  classical
  have hF0 : P4.resFinP inp ≠ 0 := fun h0 => (resFinP_monic inp).ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hI0 : P4.resInfP inp ≠ 0 := fun h0 => (resInfP_monic inp).ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hP : resPolyP inp ≠ 0 := fun h0 => by
    have := congrArg tp h0
    rw [resPolyP, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at this
    exact ((resFinP_monic inp).mul (resInfP_monic inp)).ne_zero this
  -- a factor `fe` of degree `≠ 1` of `g = resFinP` or `resInfP`, and a root `z` of it, a root of `resPolyP`
  set K := AlgebraicClosure ℚ
  obtain ⟨g, fe, hg, hfe, hne, hgz⟩ : ∃ (g : PQ) (fe : PQ × ℕ), g ≠ 0 ∧ fe ∈ factorQ g ∧ fe.1.natDegree ≠ 1 ∧
      ∀ z : K, cval z g = 0 → cval z (resPolyP inp) = 0 := by
    simp only [P4.resRatP, Bool.and_eq_false_iff, List.all_eq_false, beq_iff_eq] at h
    rcases h with ⟨fe, hfe, hne⟩ | ⟨fe, hfe, hne⟩
    · exact ⟨_, fe, hF0, hfe, hne, fun z hz => by rw [resPolyP, cval_mul', hz, zero_mul]⟩
    · exact ⟨_, fe, hI0, hfe, hne, fun z hz => by rw [resPolyP, cval_mul', hz, mul_zero]⟩
  obtain ⟨-, -, hfac⟩ := factorQ_spec g hg
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  have hmon : (tp fe.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hdeg2 : 2 ≤ (tp fe.1).natDegree := by
    have := hirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at hne; omega
  obtain ⟨z, hz⟩ : ∃ z : K, cval z fe.1 = 0 := by
    have hd : ((tp fe.1).map (algebraMap ℚ K)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨z, by rw [cval, ← Polynomial.eval_map]; exact hz⟩
  have hzP : cval z (resPolyP inp) = 0 :=
    hgz z ((mem_rootsZ hg z).1 ((mem_rootsZ_iff_factorQ hg z).2 ⟨fe, hfe, (mem_rootsZ (M2.ne_zero_of_lc hlc) z).2 hz⟩))
  obtain ⟨fe', hfe', hzfe'⟩ := (mem_rootsZ_iff_factorQ hP z).1 ((mem_rootsZ hP z).2 hzP)
  obtain ⟨-, -, hfac'⟩ := factorQ_spec (resPolyP inp) hP
  obtain ⟨hlc', hirr', -⟩ := hfac' fe' hfe'
  have hmon' : (tp fe'.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc']
  have hz' : cval z fe'.1 = 0 := (mem_rootsZ (M2.ne_zero_of_lc hlc') z).1 hzfe'
  -- both are `z`'s minimal polynomial
  have hm1 : minpoly ℚ z = tp fe.1 := (minpoly.eq_of_irreducible_of_monic hirr (by
    rw [aeval_def]; exact hz) hmon).symm
  have hm2 : minpoly ℚ z = tp fe'.1 := (minpoly.eq_of_irreducible_of_monic hirr' (by
    rw [aeval_def]; exact hz') hmon').symm
  refine ⟨fe'.1, by rw [resFactorsP_eq]; exact List.mem_map_of_mem hfe', ?_⟩
  rw [CPolynomial.natDegree_toPoly, ← hm2, hm1]
  exact hdeg2

/-- **T2 `completeOn_M4`.** -/
theorem completeOn_M4 : CompleteOn2 S4 integrateM4 where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    unfold integrateM4
    split_ifs with h1 h2 h3
    · obtain ⟨hC, hd, hrf⟩ := (P5.guard_iff inp).1 h1
      exact P5.residueFreeP_holds R hC hd hrf
    · obtain ⟨hC, hd, -⟩ := (guard2_iff inp).1 h2
      simp only [Bool.and_eq_true] at h2
      exact ratBranchP_holds _ _ inp _ hd h2.2 R
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
      have hrr : P4.resRatP inp = false := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at h2
        simpa using h2 h3
      exact rbBranchP_holds inp _ h3.2 (exists_nonlinear_of_resRatP inp hrr) R
    · exact Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
  total inp hv hS why := by
    unfold integrateM4
    split_ifs with h1 h2 h3
    · exact P5.residueFreeP_ne_refused inp why
    · obtain ⟨-, hd, hrat⟩ := (guard2_iff inp).1 h2
      exact ratBranchP_ne_refused _ _ inp _ hd hrat why
    · exact rbBranchP_ne_refused inp _ why
    · rcases hS with hS | ⟨hC, hd⟩
      · exact Risch.AlgC.M3.completeOn_M3.total inp hv hS why
      · exact absurd (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, classPB_iff]; exact ⟨hC, hd⟩) h3
  refused_of_invalid inp hv := by
    unfold integrateM4
    split_ifs with h1 h2 h3
    · obtain ⟨hC, hd, -⟩ := (P5.guard_iff inp).1 h1
      exact absurd (P5.valid_of_classP hC hd) hv
    · obtain ⟨hC, hd, -⟩ := (guard2_iff inp).1 h2
      exact absurd (P5.valid_of_classP hC hd) hv
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, classPB_iff] at h3
      exact absurd (P5.valid_of_classP h3.1 h3.2) hv
    · exact Risch.AlgC.M3.completeOn_M3.refused_of_invalid inp hv
  refused_meaning inp why hr := by
    unfold integrateM4 at hr
    split_ifs at hr with h1 h2 h3
    · exact absurd hr (P5.residueFreeP_ne_refused inp why)
    · obtain ⟨-, hd, hrat⟩ := (guard2_iff inp).1 h2
      exact absurd hr (ratBranchP_ne_refused _ _ inp _ hd hrat why)
    · exact absurd hr (rbBranchP_ne_refused inp _ why)
    · have hm := Risch.AlgC.M3.completeOn_M3.refused_meaning inp why hr
      cases why with
      | outOfScope =>
        rintro (hS | ⟨hC, hd⟩)
        · exact hm hS
        · exact h3 (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, classPB_iff]; exact ⟨hC, hd⟩)
      | _ => exact hm

end Risch.AlgC.M4.P8
