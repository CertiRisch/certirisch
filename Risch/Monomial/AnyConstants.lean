import Risch.Monomial.Specialize
import Risch.DifferentialAlgebra.Elementary
import Risch.Monomial.Converse

/-!
# New constants do not help: H7 (ADR 0004, T14)

**Bronstein Thm 5.5.2** (p.144): if `Const(F)` is algebraically closed and
`f ∈ F` has an antiderivative in *some* elementary extension of `F` (new
constants allowed, S8), then `f` has a Liouville form over `F`.

Proof (Bronstein pp.144–145):
1. Rebase at `M = F⟮Const(L)⟯`, which has the constants of `L`, so `L` is an
   elementary extension of `M` in the sense of S7 and H4 gives a Liouville
   form over `M`. `M` is usually infinite-dimensional over `F`, so it gets
   the restricted derivation (`restrictDifferential`, ADR 0004 D6).
2. The finitely many `cᵢ`, `uᵢ`, `v` lie in `F⟮a₁, …, aₘ⟯` for finitely many
   constants `aⱼ` of `L`; Bronstein asserts instead that `Const(L)` is
   finitely generated, which is not needed.
3. Write them as quotients of polynomials in the `aⱼ`, and specialize the
   `aⱼ` to constants of `F` (`exists_liouville_form_of_const`, by Lemma 3.3.6).
-/

namespace Risch

open MvPolynomial
open scoped Differential

universe u

/-- Elements of `F⟮a⟯` are quotients of polynomials in `a`. -/
lemma exists_aeval_div {F L : Type*} [Field F] [Field L] [Algebra F L] {σ : Type*} (a : σ → L)
    {x : L} (hx : x ∈ IntermediateField.adjoin F (Set.range a)) :
    ∃ P Q : MvPolynomial σ F, aeval a Q ≠ 0 ∧ x = aeval a P / aeval a Q := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : aeval a Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ]⟩
  · exact ⟨P, Q, hQ, rfl⟩

/-- **H7** (Bronstein Thm 5.5.2, p.144): new constants do not help when the
constants are algebraically closed. -/
theorem liouville_anyConstants {F : Type u} [Field F] [CharZero F] [Differential F] {f : F}
    (hC : ConstantsAlgClosed F) (h : HasElementaryIntegralAnyConstants F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  classical
  obtain ⟨L, _, _, _, _, ⟨T⟩, g, hg⟩ := h
  have : IsAlgClosed (Constants F) := hC
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F L)
  -- 1. rebase at `M = F⟮Const(L)⟯`
  set M := IntermediateField.adjoin F (Constants L : Set L)
  have hM : ∀ x ∈ M, x′ ∈ M := adjoin_deriv_mem _ fun s hs => by
    rw [show s′ = 0 from hs]
    exact zero_mem _
  let := restrictDifferential M hM
  let := differentialAlgebra_restrict_top M hM
  have : CharZero M := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F M)
  have hMC : Differential.ContainConstants M L :=
    ⟨fun {y} hy => ⟨⟨y, IntermediateField.subset_adjoin F _ hy⟩, rfl⟩⟩
  have hle : ∀ S : Set L, (IntermediateField.adjoin F S : Set L) ⊆
      IntermediateField.adjoin M S := fun S x hx =>
    (IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin M S) :
      IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F) hx
  have hTM : ElementaryTower M L :=
    { n := T.n
      gen := T.gen
      elementary := fun i => (T.elementary i).mono (hle _)
      top := eq_top_iff.mpr fun x _ => hle _ (by rw [T.top]; trivial) }
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := liouville (F := M)
    (f := ⟨algebraMap F L f, IntermediateField.algebraMap_mem _ _⟩)
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hMC, ⟨hTM⟩, g, by
      rw [hg]; rfl⟩
  have hfL : algebraMap F L f = ∑ i, (c i : L) * Differential.logDeriv (u i : L) + (v : L)′ := by
    have := congrArg (algebraMap M L) hf
    simp only [map_add, map_sum, map_mul] at this
    exact this
  have hcL : ∀ i, (c i : L)′ = 0 := fun i => by
    rw [← coe_restrictDifferential_deriv M hM, hc i]
    rfl
  -- 2. finitely many constants
  have hfin : ∀ x : Option ι, ∃ T : Finset L, (T : Set L) ⊆ Constants L ∧
      (Option.elim x (v : L) fun i => (u i : L)) ∈ IntermediateField.adjoin F (T : Set L) :=
    fun x => IntermediateField.exists_finset_of_mem_adjoin (by
      cases x
      · exact v.2
      · exact (u _).2)
  choose Tx hTx hxT using hfin
  set T₀ : Finset L := Finset.univ.biUnion Tx ∪ Finset.univ.image (fun i => (c i : L)) ∪
    Finset.univ.image (fun i => -(c i : L))
  have hT₀ : ∀ y ∈ T₀, y′ = 0 := by
    intro y hy
    simp only [T₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hy
    rcases hy with (⟨x, hx⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hTx x hx
    · exact hcL i
    · rw [Derivation.map_neg, hcL i, neg_zero]
  let σ := ↥(T₀ : Set L)
  let a : σ → L := Subtype.val
  have ha : ∀ j, (a j)′ = 0 := fun j => hT₀ _ j.2
  have hmem : ∀ x : Option ι, (Option.elim x (v : L) fun i => (u i : L)) ∈
      IntermediateField.adjoin F (Set.range a) := fun x => by
    rw [Subtype.range_coe]
    refine IntermediateField.adjoin.mono F _ _ (fun y hy => ?_) (hxT x)
    simp only [T₀, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨x, hy⟩)
  -- 3. quotients of polynomials
  obtain ⟨V, W, hW, hvVW⟩ := exists_aeval_div a (hmem none)
  have hu := fun i => exists_aeval_div a (hmem (some i))
  choose P Q hQ huPQ using hu
  set P' : ι → MvPolynomial σ F := fun i => if u i = 0 then 1 else P i
  set Q' : ι → MvPolynomial σ F := fun i => if u i = 0 then 1 else Q i
  have hP' : ∀ i, aeval a (P' i) ≠ 0 := fun i => by
    by_cases h0 : u i = 0
    · simp [P', h0]
    · simp only [P', h0, ↓reduceIte]
      intro hP0
      apply h0
      simpa [hP0] using huPQ i
  have hQ' : ∀ i, aeval a (Q' i) ≠ 0 := fun i => by
    by_cases h0 : u i = 0
    · simp [Q', h0]
    · simpa [Q', h0] using hQ i
  have hlog : ∀ i, (c i : L) * Differential.logDeriv (u i : L) =
      (c i : L) * Differential.logDeriv (aeval a (P' i)) +
        -(c i : L) * Differential.logDeriv (aeval a (Q' i)) := fun i => by
    by_cases h0 : u i = 0
    · simp [P', Q', h0, Differential.logDeriv]
    · have := huPQ i
      simp only [Option.elim] at this
      simp only [P', Q', h0, ↓reduceIte]
      rw [this, Differential.logDeriv_div _ _ (by simpa [P', h0] using hP' i) (hQ i)]
      ring
  let k : ι ⊕ ι → σ := Sum.elim (fun i => ⟨c i, by simp [T₀]⟩) (fun i => ⟨-(c i : L), by simp [T₀]⟩)
  let R : ι ⊕ ι → MvPolynomial σ F := Sum.elim P' Q'
  have hR : ∀ j, aeval a (R j) ≠ 0 := fun j => by
    cases j
    · exact hP' _
    · exact hQ' _
  obtain ⟨c', hc', u', v', h'⟩ := exists_liouville_form_of_const f a ha k R V W hR hW (by
    rw [hfL, Fintype.sum_sum_type]
    simp only [Option.elim] at hvVW
    rw [← hvVW, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hlog i)
  exact ⟨ι ⊕ ι, inferInstance, c', hc', u', v', h'⟩

/-- With H7 and H8: S7 ↔ S8 when the constants are algebraically closed. -/
theorem hasElementaryIntegral_iff_anyConstants {F : Type u} [Field F] [CharZero F]
    [Differential F] (hC : ConstantsAlgClosed F) {f : F} :
    HasElementaryIntegral F f ↔ HasElementaryIntegralAnyConstants F f :=
  ⟨HasElementaryIntegral.anyConstants, fun h =>
    hasElementaryIntegral_of_liouville (liouville_anyConstants hC h)⟩

end Risch
