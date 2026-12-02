import Risch.AlgC.M2.RB.LogDefs
import Risch.AlgC.M2.RB.PsiSound
import Risch.AlgC.M2.RB.ResRoot
import Risch.AlgC.M2.RB.RatPart

/-!
# ADR 0058 part B, B4: M2-S17 `logBlocks_res` (the blocks carry the residues)

As amended in §11i (the scales `gs`; signed off 2026-12-01) and §11i's addition (`hm`, `hN`; T7 at B4,
signed off 2026-12-01). The proof: `res_P(c·u′/u) = c·ord_P u` (`res_logDeriv`; both sides `0` when
`u = 0`), so by `hu` block `i` has residue `Σ_ρ ψᵢ^{(ρ)}(π_ρ(res))`; linear factors' maps are `0`
(M2-S12c), so the blocks' residue is `reconE` of the residue, which is the residue itself (M2-S12a):
the residue is `e·z` with `z` a root of a factor (M2-S21′, `factorQ`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

section

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma cval_mul' (ρ : Ck) (a b : PQ) : cval ρ (a * b) = cval ρ a * cval ρ b := by
  simp [cval, CPolynomial.toPoly_mul, eval₂_mul]

/-- A monomial's factors are linear (the only root is `0`). -/
lemma factorQ_linear_of_isMonoZ {P : PQ} (hP : isMonoZ P = true) :
    ∀ fe ∈ factorQ P, fe.1.natDegree = 1 := by
  intro fe hfe
  have hmono := (isMonoZ_iff P).1 hP
  have hP0 : P ≠ 0 := fun h0 => hmono.1 (by rw [h0, CPolynomial.toPoly_zero])
  obtain ⟨-, -, hfac⟩ := factorQ_spec P hP0
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  have hfe0 : fe.1 ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  set K := AlgebraicClosure ℚ
  have hdeg : (tp fe.1).map (algebraMap ℚ K) ≠ 0 ∧ 0 < ((tp fe.1).map (algebraMap ℚ K)).degree := by
    rw [degree_map]
    exact ⟨Polynomial.map_ne_zero hirr.ne_zero, degree_pos_of_irreducible hirr⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg.2.ne'
  have hαq : α ∈ rootsZ K fe.1 := by
    rw [mem_rootsZ hfe0]
    rwa [IsRoot, eval_map] at hα
  have hαP := (mem_rootsZ hP0 α).1 ((mem_rootsZ_iff_factorQ hP0 α).2 ⟨fe, hfe, hαq⟩)
  rw [hmono.eq, eval₂_mul, eval₂_C, eval₂_X_pow] at hαP
  have hlc0 : algebraMap ℚ K (tp P).leadingCoeff ≠ 0 := by
    rw [_root_.map_ne_zero]; exact leadingCoeff_ne_zero.2 hmono.1
  have hα0 : α = 0 := by
    rcases mul_eq_zero.1 hαP with h | h
    · exact absurd h hlc0
    · exact pow_eq_zero_iff'.1 h |>.1
  have hc0 : (tp fe.1).coeff 0 = 0 := by
    have h := hαq
    rw [mem_rootsZ hfe0, hα0, eval₂_at_zero] at h
    exact (algebraMap ℚ K).injective (by rw [h, map_zero])
  obtain ⟨r, hr⟩ := X_dvd_iff.2 hc0
  have hr0 : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hr, h0, mul_zero])
  rcases hirr.isUnit_or_isUnit hr with hX | hu
  · exact absurd hX not_isUnit_X
  · rw [CPolynomial.natDegree_toPoly, hr, natDegree_mul X_ne_zero hr0, natDegree_X,
      natDegree_eq_zero_of_isUnit hu]

end

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- A `filterMap` over a range, summed. -/
lemma filterMap_map_sum {α M : Type*} [AddCommMonoid M] (n : ℕ) (c : ℕ → Prop) [DecidablePred c]
    (b : ℕ → α) (g : α → M) :
    (((List.range n).filterMap fun i => if c i then some (b i) else none).map g).sum =
      ∑ i ∈ Finset.range n, if c i then g (b i) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases hc : c n <;> simp [hc]

/-- The residue as an additive map. -/
noncomputable def resHom (p : DPlace Ck L) : L →+ Ck where
  toFun := p.res
  map_zero' := by
    have := p.res_add 0 0
    simp only [add_zero] at this
    exact left_eq_add.1 this
  map_add' := p.res_add

lemma res_sub (p : DPlace Ck L) (a b : L) : p.res (a - b) = p.res a - p.res b :=
  map_sub (resHom p) a b

lemma res_list_sum (p : DPlace Ck L) (l : List L) : p.res l.sum = (l.map p.res).sum :=
  map_list_sum (resHom p) l

/-- One entry's residue: `cval(g·c/(m·N))·ord u = cval(c)·coord` under `hu`'s equation. -/
lemma res_entry (p : DPlace Ck L) (R : AlgReal inp Ck L) (ρ : Ck) (c : PQ) (g m N : ℕ) (hm : m ≠ 0)
    (hN : N ≠ 0) (u : AElt) (w : ℚ)
    (hu : (g : ℚ) * ((p.φ (R.eval ρ u)).order : ℚ) = (m : ℚ) * (N : ℚ) * w) :
    p.res (algebraMap Ck L (cval ρ (pC ((g : ℚ) / ((m : ℚ) * (N : ℚ))) * c)) *
      (R.eval ρ u)′ / R.eval ρ u) = cval ρ c * (w : Ck) := by
  have hmN : ((m : ℚ) * (N : ℚ)) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hN)
  rw [mul_div_assoc, p.res_const_mul, cval_mul', cval_pC]
  by_cases hu0 : R.eval ρ u = 0
  · have hw : w = 0 := by
      rw [hu0, map_zero, HahnSeries.order_zero, Int.cast_zero, mul_zero] at hu
      exact (mul_eq_zero.1 hu.symm).resolve_left hmN
    rw [hu0, div_zero, hw]
    have := (resHom p).map_zero
    simp only [resHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]; simp
  · rw [p.res_logDeriv hu0]
    have hw : w = (g : ℚ) / ((m : ℚ) * (N : ℚ)) * ((p.φ (R.eval ρ u)).order : ℚ) := by
      field_simp; linarith [hu]
    rw [hw]; push_cast; ring

/-- **M2-S17 (as amended in §11i, with §11i's addition `hm`, `hN`).** -/
theorem logBlocks_res (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ))
    (hcs : checkPsi F (resFactors inp) cs = true)
    (hnl : ∃ R ∈ resFactors inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0)
    (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactors inp).length →
      2 ≤ ((resFactors inp).getD i 0).natDegree →
      ∀ k < ((resFactors inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactors inp).getD i 0),
      ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) *
        ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) *
          coordAt ((resFactors inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R - ((logBlocks inp cs ms Ns gs us).map (blockVal R)).sum) = 0 := by
  classical
  set Rs := resFactors inp with hRs
  set v := p.res (R.gVal - g0Val R) with hv
  -- every factor: monic irreducible, degree `≥ 1`
  have hP0 : isMonoZ (resPoly (upper (red inp))) = false := by
    obtain ⟨R0, hR0, h2⟩ := hnl
    by_contra hmono
    rw [Bool.not_eq_false] at hmono
    rw [hRs, resFactors_eq] at hR0
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hR0
    have := factorQ_linear_of_isMonoZ hmono fe hfe
    omega
  obtain ⟨-, hspec⟩ := resFactors_spec inp hS.1 hS.2 hP0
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
  have hsum : p.res ((logBlocks inp cs ms Ns gs us).map (blockVal R)).sum = reconE Rs cs v := by
    rw [logBlocks, ← hRs, filterMap_map_sum, p.res_sum, reconE]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with h2
    · exact hblock i hi' h2
    · rw [show p.res 0 = 0 from (resHom p).map_zero]; exact (hlin i hi' h2).symm
  -- the residue lies in the span of the factors' roots
  have hspan : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)) := by
    obtain ⟨e, z, -, hez, hz⟩ := res_root hS hlen R p
    rw [← hv] at hez
    rw [hez]
    rcases hz with rfl | hz
    · rw [mul_zero]; exact Submodule.zero_mem _
    have hg0 : resPoly (upper (red inp)) ≠ 0 := by
      intro h0
      obtain ⟨R0, hR0, -⟩ := hnl
      rw [hRs, resFactors_eq, h0, show factorQ 0 = [] by unfold factorQ; simp] at hR0
      simp at hR0
    obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZ_iff_factorQ hg0 z).1 ((mem_rootsZ hg0 z).2 hz)
    have hmem : z ∈ ⋃ R ∈ Rs, (rootsZ Ck R : Set Ck) := by
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨fe.1, by rw [hRs, resFactors_eq]; exact List.mem_map_of_mem hfe, hzfe⟩
    have := Submodule.smul_mem (Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) (e : ℚ)
      (Submodule.subset_span hmem)
    rwa [Rat.smul_def, Rat.cast_natCast] at this
  have hRs' : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R) := fun R hR =>
    ⟨(hspec R hR).1, (hspec R hR).2.1⟩
  rw [res_sub, hsum, checkPsi_sound F Rs hRs' cs hcs v hspan, sub_self]

end Risch.AlgC.M2
