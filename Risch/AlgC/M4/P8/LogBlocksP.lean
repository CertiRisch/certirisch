import Risch.AlgC.M4.P8.RbBranchTotP
import Risch.AlgC.M4.P4.S1
import Risch.AlgC.M3.LogBlocks3

/-!
# ADR 0062 P8-S4 (part): the log blocks carry `g`'s residues (M2-S17 / M3's `logBlocks_res3` on P)

`logBlocks_resP`: if every coordinate's log argument has order `(m·N/g)·coord_k(avg res g)` at every place (`hu`),
the residue of `g − Σ blockVal` is zero everywhere. As M3's proof: each block's residue is `ψ`'s value at the averaged
residue (`res_entry`), linear factors contribute nothing (`checkPsi_linear_zero`), so the blocks' residue is
`reconE` (`checkPsi_sound`), and the residue lies in the span of the factors' roots: on P a residue is `m·z` with `z`
a root of `resFinP` or `resInfP` (`res_root_P'`), hence of `resPolyP` and of one of `resFactorsP`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

lemma mem_logBlocksP {inp : AlgInput} {cs : List (List PQ)} {ms Ns : List ℕ} {gs : List (List ℕ)}
    {us : List (List AElt)} {b : PQ × List (PQ × AElt)} (hb : b ∈ logBlocksP inp cs ms Ns gs us) :
    ∃ i < (resFactorsP inp).length, 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
      b = ((resFactorsP inp).getD i 0, logEntries ((resFactorsP inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i [])) := by
  unfold logBlocksP at hb
  obtain ⟨i, hi, hb⟩ := List.mem_filterMap.1 hb
  split_ifs at hb with h2
  · exact ⟨i, List.mem_range.1 hi, h2, (Option.some_inj.1 hb).symm⟩

lemma resFactorsP_eq (inp : AlgInput) : resFactorsP inp = (factorQ (resPolyP inp)).map (·.1) := by
  by_cases h0 : resPolyP inp = 0
  · simp [resFactorsP, h0, factorQ]
  refine List.map_congr_left fun fe hfe => ?_
  rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
  exact CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **The log blocks carry the residues** (M2-S17 on P). -/
theorem logBlocks_resP (F : FactorDeliverable) (hC : ClassP inp.C) (hd : inp.den ≠ 0) (cs : List (List PQ))
    (hcs : checkPsi F (resFactorsP inp) cs = true)
    (hnl : ∃ R ∈ resFactorsP inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0)
    (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactorsP inp).length →
      2 ≤ ((resFactorsP inp).getD i 0).natDegree →
      ∀ k < ((resFactorsP inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactorsP inp).getD i 0),
      ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) *
        ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) *
          coordAt ((resFactorsP inp).getD i 0).natDegree ρ (avgOver ρ (p.res R.gVal)) k)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksP inp cs ms Ns gs us).map (blockVal R)).sum) = 0 := by
  classical
  set Rs := resFactorsP inp with hRs
  set v := p.res R.gVal with hv
  obtain ⟨-, hspec⟩ := resFactorsP_spec inp
  have hblock : ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree →
      p.res (blockVal R (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1)
        (Ns.getD i 1) (gs.getD i []) (us.getD i []))) =
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) := by
    intro i hi h2
    rw [blockVal, p.res_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [res_list_sum, logEntries, List.map_map, List.map_map, M2.list_sum_range, psiAt]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact res_entry p R ρ _ _ _ _ (hm i) (hN i) _ _
      (hu Ck L R i hi h2 k (Finset.mem_range.1 hk) ρ hρ p)
  have hlin : ∀ i < Rs.length, ¬ 2 ≤ (Rs.getD i 0).natDegree →
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) = 0 := by
    intro i hi h2
    have hmem : Rs.getD i 0 ∈ Rs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have h1 : (Rs.getD i 0).natDegree = 1 := by have := (hspec _ hmem).2.2.1; omega
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [h1]
    exact checkPsi_linear_zero F Rs cs hcs hnl i hi h1 ρ _
  have hsum : p.res ((logBlocksP inp cs ms Ns gs us).map (blockVal R)).sum = reconE Rs cs v := by
    rw [logBlocksP, ← hRs, filterMap_map_sum, p.res_sum, reconE]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with h2
    · exact hblock i hi' h2
    · rw [show p.res 0 = 0 from (resHom p).map_zero]; exact (hlin i hi' h2).symm
  have hspan : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)) := by
    obtain ⟨e, z, -, hez, hz⟩ := P4.res_root_P' hC hd R p
    rw [← hv] at hez
    rw [hez]
    rcases hz with rfl | hz
    · rw [mul_zero]; exact Submodule.zero_mem _
    replace hz : cval z (resPolyP inp) = 0 := by
      rw [resPolyP, cval_mul']
      rcases hz with h | h <;> simp [h]
    have hg0 : resPolyP inp ≠ 0 := by
      intro h0
      obtain ⟨R0, hR0, -⟩ := hnl
      rw [hRs, resFactorsP_eq, h0, show factorQ 0 = [] by unfold factorQ; simp] at hR0
      simp at hR0
    obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZ_iff_factorQ hg0 z).1 ((mem_rootsZ hg0 z).2 hz)
    have hmem : z ∈ ⋃ R ∈ Rs, (rootsZ Ck R : Set Ck) := by
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨fe.1, by rw [hRs, resFactorsP_eq]; exact List.mem_map_of_mem hfe, hzfe⟩
    have := Submodule.smul_mem (Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) (e : ℚ)
      (Submodule.subset_span hmem)
    rwa [Rat.smul_def, Rat.cast_intCast] at this
  have hRs' : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R) := fun R hR =>
    ⟨(hspec R hR).1, (hspec R hR).2.1⟩
  rw [res_sub, hsum, checkPsi_sound F Rs hRs' cs hcs v hspan, sub_self]

end Risch.AlgC.M4.P8
