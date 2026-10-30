import Risch.DifferentialAlgebra.Elementary

/-!
# The converse of Liouville's theorem: H8 (ADR 0004, T13)

If `f = Σ cᵢ·uᵢ′/uᵢ + v′` in `F`, with constants `cᵢ`, then `f` has an
elementary integral (Rosenlicht 1972 §5, p.968, "an easy converse";
lemma-map LIO-4).

The extension adjoins the logarithms `log uᵢ` one at a time, each as a
model `L(t)` with `t′ = uᵢ′/uᵢ`. It skips any `uᵢ` whose `uᵢ′/uᵢ` already has
an antiderivative in the field built so far, so each adjoined `t` adds no
new constants (H2a). Every generator is a logarithm of an element of `F`, so
each is elementary over any intermediate field, and the order of the tower
does not matter.
-/

namespace Risch

open Polynomial
open scoped Differential

universe u

section Logs

variable {F L : Type*} [Field F] [Field L] [Differential F] [Differential L] [Algebra F L]
  [DifferentialAlgebra F L]

/-- Generators that are logarithms of elements of `F` form an elementary tower. -/
lemma nonempty_elementaryTower_of_logs {n : ℕ} (gen : Fin n → L)
    (hlog : ∀ i, ∃ u : F, u ≠ 0 ∧ (gen i)′ = algebraMap F L (Differential.logDeriv u))
    (htop : IntermediateField.adjoin F (Set.range gen) = ⊤) : Nonempty (ElementaryTower F L) :=
  ⟨{ n := n
     gen := gen
     elementary := fun i => by
       obtain ⟨u, hu, h⟩ := hlog i
       refine Or.inr (Or.inl ⟨⟨algebraMap F L u, IntermediateField.algebraMap_mem _ _⟩,
         fun h0 => hu ((_root_.map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F L)).mp
           (congrArg Subtype.val h0)), ?_⟩)
       rw [h, ← Differential.logDeriv_algebraMap]
     top := htop }⟩

end Logs

section Step

variable {F L : Type u} [Field F] [Field L] [Differential F] [Differential L] [Algebra F L]
  [DifferentialAlgebra F L] [CharZero F] [Differential.ContainConstants F L]

omit [DifferentialAlgebra F L] in
/-- One step: adjoin `t` with `t′ = u′/u` to `L`, when `u′/u` has no
antiderivative in `L`. No new constants (H2a), and the generators stay
logarithms of elements of `F`. -/
lemma logStep (u : F) (hu : u ≠ 0)
    (hw : ∀ w : L, w′ ≠ algebraMap F L (Differential.logDeriv u)) {n : ℕ} (gen : Fin n → L)
    (hlog : ∀ i, ∃ u : F, u ≠ 0 ∧ (gen i)′ = algebraMap F L (Differential.logDeriv u))
    (htop : IntermediateField.adjoin F (Set.range gen) = ⊤) :
    Differential.ContainConstants F
        (MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))) ∧
      ∃ gen' : Fin (n + 1) → MonomialExt L (C (algebraMap F L (Differential.logDeriv u))),
        (∀ i, ∃ u : F, u ≠ 0 ∧ (gen' i)′ = algebraMap F _ (Differential.logDeriv u)) ∧
        IntermediateField.adjoin F (Set.range gen') = ⊤ ∧
        (MonomialExt.t : MonomialExt L (C (algebraMap F L (Differential.logDeriv u))))′ =
          algebraMap F _ (Differential.logDeriv u) := by
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F L)
  have ht := MonomialExt.deriv_t_of_eq_C
    (η := C (algebraMap F L (Differential.logDeriv u))) rfl
  have ht' := ht
  rw [← IsScalarTower.algebraMap_apply] at ht'
  refine ⟨⟨fun {y} hy => ?_⟩, Fin.cons MonomialExt.t (fun i => algebraMap L _ (gen i)), ?_, ?_,
    ht'⟩
  · have hnc := noNewConstants_of_primitive
      (MonomialExt.t : MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))) _ ht
      (MonomialExt.transcendental_t _) hw
    obtain ⟨z, rfl⟩ := hnc y (by rw [MonomialExt.adjoin_t]; trivial) hy
    have hz : z′ = 0 := FaithfulSMul.algebraMap_injective L
      (MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))) (by
        rw [← deriv_algebraMap, hy, map_zero])
    obtain ⟨c, rfl⟩ := Differential.ContainConstants.mem_range_of_deriv_eq_zero (A := F) hz
    exact ⟨c, (IsScalarTower.algebraMap_apply F L _ c).symm⟩
  · intro i
    refine Fin.cases ⟨u, hu, by rw [Fin.cons_zero, ht']⟩ (fun i => ?_) i
    obtain ⟨v, hv, h⟩ := hlog i
    exact ⟨v, hv, by rw [Fin.cons_succ, deriv_algebraMap, h, ← IsScalarTower.algebraMap_apply]⟩
  · rw [Fin.range_cons]
    set S := IntermediateField.adjoin F (insert MonomialExt.t
      (Set.range fun i => algebraMap L (MonomialExt L (C (algebraMap F L
        (Differential.logDeriv u)))) (gen i)))
    have hL : ∀ y : L, algebraMap L _ y ∈ S := by
      intro y
      have hy : y ∈ IntermediateField.adjoin F (Set.range gen) := by rw [htop]; trivial
      have hmap : algebraMap L (MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))) y ∈
          (IntermediateField.adjoin F (Set.range gen)).map (IsScalarTower.toAlgHom F L _) :=
        ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at hmap
      refine IntermediateField.adjoin.mono F _ _ ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    let C' : IntermediateField L _ := S.toSubfield.toIntermediateField hL
    have hle : IntermediateField.adjoin L {MonomialExt.t} ≤ C' :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin F _ (Set.mem_insert _ _))
    rw [MonomialExt.adjoin_t] at hle
    exact eq_top_iff.mpr fun z _ => hle IntermediateField.mem_top

end Step

/-- Adjoin logarithms until each `a ∈ s` (a logarithmic derivative in `F`)
has an antiderivative. -/
theorem exists_logExtension {F : Type u} [Field F] [CharZero F] [Differential F] :
    ∀ (s : List F), (∀ a ∈ s, ∃ u : F, a = Differential.logDeriv u) →
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
      (_ : DifferentialAlgebra F L) (_ : Differential.ContainConstants F L),
      (∃ (n : ℕ) (gen : Fin n → L),
        (∀ i, ∃ u : F, u ≠ 0 ∧ (gen i)′ = algebraMap F L (Differential.logDeriv u)) ∧
        IntermediateField.adjoin F (Set.range gen) = ⊤) ∧
      ∀ a ∈ s, ∃ g : L, g′ = algebraMap F L a
  | [], _ => ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨fun {x} _ => ⟨x, rfl⟩⟩, ⟨0, Fin.elim0, fun i => i.elim0, by
        rw [Set.range_eq_empty, IntermediateField.adjoin_empty,
          IntermediateField.bot_eq_top_iff_finrank_eq_one, Module.finrank_self]⟩, by simp⟩
  | a :: s, hs => by
    obtain ⟨L, _, _, _, _, _, ⟨n, gen, hlog, htop⟩, hg⟩ :=
      exists_logExtension s fun b hb => hs b (List.mem_cons_of_mem a hb)
    obtain ⟨u, rfl⟩ := hs _ List.mem_cons_self
    by_cases hw : ∃ w : L, w′ = algebraMap F L (Differential.logDeriv u)
    · refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨n, gen, hlog, htop⟩, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hw
      · exact hg b hb
    · push Not at hw
      have hu : u ≠ 0 := by
        rintro rfl
        exact hw 0 (by simp [Differential.logDeriv])
      obtain ⟨hc, gen', hlog', htop', ht⟩ := logStep u hu hw gen hlog htop
      refine ⟨MonomialExt L (C (algebraMap F L (Differential.logDeriv u))), inferInstance,
        inferInstance, inferInstance, inferInstance, hc, ⟨n + 1, gen', hlog', htop'⟩,
        fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨MonomialExt.t, ht⟩
      · obtain ⟨g, hg⟩ := hg b hb
        exact ⟨algebraMap L _ g, by rw [deriv_algebraMap, hg, ← IsScalarTower.algebraMap_apply]⟩

/-- **H8** (LIO-4; Rosenlicht 1972 §5, p.968, "an easy converse"). -/
theorem hasElementaryIntegral_of_liouville {F : Type u} [Field F] [CharZero F] [Differential F]
    {f : F} (h : ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F)
      (v : F), f = ∑ i, c i * Differential.logDeriv (u i) + v′) :
    HasElementaryIntegral F f := by
  classical
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := h
  obtain ⟨L, _, _, _, _, _, ⟨n, gen, hlog, htop⟩, hg⟩ := exists_logExtension
    ((Finset.univ : Finset ι).toList.map fun i => Differential.logDeriv (u i))
    (by simp)
  have hgi : ∀ i, ∃ g : L, g′ = algebraMap F L (Differential.logDeriv (u i)) := fun i =>
    hg _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
  choose g hg' using hgi
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    nonempty_elementaryTower_of_logs gen hlog htop,
    ∑ i, algebraMap F L (c i) * g i + algebraMap F L v, ?_⟩
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, deriv_algebraMap, hc, hg',
    map_zero, mul_zero, add_zero, map_mul]

/-- H4 and H8 together (LIO-5): `f` has an elementary integral iff it has a
Liouville form over `F`. -/
theorem elementary_iff_liouville_form {F : Type u} [Field F] [CharZero F] [Differential F]
    {f : F} : HasElementaryIntegral F f ↔
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
        f = ∑ i, c i * Differential.logDeriv (u i) + v′ :=
  ⟨liouville, hasElementaryIntegral_of_liouville⟩

end Risch
