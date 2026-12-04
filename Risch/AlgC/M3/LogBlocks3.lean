import Risch.AlgC.M3.ResFactors3
import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M2.RB.LogBlocks

/-!
# ADR 0060 stage S3: M3-K1 `logBlocks_res3` (M2-S17 over the joined list)

Milestone 2's proof, over `resFactors3`: a residue is `e·z` with `z` a root of `resPoly` (finite places) or
of `R∞` (places at infinity, M3-S4: `res_root3`), so a root of `resPoly3 = resPoly·R∞` and of one of its
factors (`resFactors3_eq`, `factorQ`). General apart from `res_root3`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.AlgC.M1

/-- The joined list is `factorQ`'s factors of `resPoly3` (already monic). -/
lemma resFactors3_eq (inp : AlgInput) : resFactors3 inp = (factorQ (resPoly3 inp)).map (·.1) := by
  by_cases h0 : resPoly3 inp = 0
  · simp [resFactors3, h0, factorQ]
  refine List.map_congr_left fun fe hfe => ?_
  rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
  exact CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Risch Risch.GC Risch.GCInt CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-logBlocks_res (`logBlocks_res`; source: M2-S17 [as amended in §11i, with §11i's addition 'hm', 'hN']).** Generated K1 text (ADR 0060 part 2). -/
theorem logBlocks_res3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ))
    (hcs : checkPsi F (Risch.AlgC.M3.resFactors3 inp) cs = true)
    (hnl : ∃ R ∈ Risch.AlgC.M3.resFactors3 inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0)
    (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (Risch.AlgC.M3.resFactors3 inp).length →
      2 ≤ ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree →
      ∀ k < ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((Risch.AlgC.M3.resFactors3 inp).getD i 0),
      ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) *
        ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) *
          coordAt ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R - ((Risch.AlgC.M3.logBlocks3 inp cs ms Ns gs us).map (blockVal R)).sum) = 0 := by
  classical
  set Rs := Risch.AlgC.M3.resFactors3 inp with hRs
  set v := p.res (R.gVal - g0Val R) with hv
  -- every factor: monic irreducible, degree `≥ 1`
  have hP0 : isMonoZ (Risch.AlgC.M3.resPoly3 inp) = false := by
    obtain ⟨R0, hR0, h2⟩ := hnl
    by_contra hmono
    rw [Bool.not_eq_false] at hmono
    rw [hRs, resFactors3_eq] at hR0
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hR0
    have := factorQ_linear_of_isMonoZ hmono fe hfe
    omega
  obtain ⟨-, hspec⟩ := resFactors_spec3 inp hS.1 hS.2 hP0
  -- block `i`'s residue
  have hblock : ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree →
      p.res (blockVal R (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1)
        (Ns.getD i 1) (gs.getD i []) (us.getD i []))) =
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) := by
    intro i hi h2
    rw [blockVal, p.res_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [res_list_sum, logEntries, List.map_map, List.map_map, list_sum_range, psiAt]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact res_entry p R ρ _ _ _ _ (hm i) (hN i) _ _
      (hu Ck L R i hi h2 k (Finset.mem_range.1 hk) ρ hρ p)
  -- linear factors contribute nothing
  have hlin : ∀ i < Rs.length, ¬ 2 ≤ (Rs.getD i 0).natDegree →
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) = 0 := by
    intro i hi h2
    have hmem : Rs.getD i 0 ∈ Rs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have h1 : (Rs.getD i 0).natDegree = 1 := by have := (hspec _ hmem).2.2.1; omega
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [h1]
    exact checkPsi_linear_zero F Rs cs hcs hnl i hi h1 ρ _
  -- the blocks' residue is `reconE`
  have hsum : p.res ((Risch.AlgC.M3.logBlocks3 inp cs ms Ns gs us).map (blockVal R)).sum = reconE Rs cs v := by
    rw [Risch.AlgC.M3.logBlocks3, ← hRs, filterMap_map_sum, p.res_sum, reconE]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with h2
    · exact hblock i hi' h2
    · rw [show p.res 0 = 0 from (resHom p).map_zero]; exact (hlin i hi' h2).symm
  -- the residue lies in the span of the factors' roots
  have hspan : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)) := by
    obtain ⟨e, z, -, hez, hz⟩ := res_root3 hS.1 hS.2 hlen R p
    rw [← hv] at hez
    rw [hez]
    rcases hz with rfl | hz
    · rw [mul_zero]; exact Submodule.zero_mem _
    replace hz : cval z (Risch.AlgC.M3.resPoly3 inp) = 0 := by
      rw [Risch.AlgC.M3.resPoly3, cval_mul']
      rcases hz with h | h <;> simp [h]
    have hg0 : Risch.AlgC.M3.resPoly3 inp ≠ 0 := by
      intro h0
      obtain ⟨R0, hR0, -⟩ := hnl
      rw [hRs, resFactors3_eq, h0, show factorQ 0 = [] by unfold factorQ; simp] at hR0
      simp at hR0
    obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZ_iff_factorQ hg0 z).1 ((mem_rootsZ hg0 z).2 hz)
    have hmem : z ∈ ⋃ R ∈ Rs, (rootsZ Ck R : Set Ck) := by
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨fe.1, by rw [hRs, resFactors3_eq]; exact List.mem_map_of_mem hfe, hzfe⟩
    have := Submodule.smul_mem (Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) (e : ℚ)
      (Submodule.subset_span hmem)
    rwa [Rat.smul_def, Rat.cast_natCast] at this
  have hRs' : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R) := fun R hR =>
    ⟨(hspec R hR).1, (hspec R hR).2.1⟩
  rw [res_sub, hsum, checkPsi_sound F Rs hRs' cs hcs v hspan, sub_self]
end Risch.AlgC.M2
end
