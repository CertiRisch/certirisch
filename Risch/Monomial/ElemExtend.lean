import Risch.Monomial.Converse

/-!
# Extending an elementary tower by a logarithm (ADR 0005 P10a)

* `IsElementaryOver.map`: elementarity transports along an `F`-algebra map commuting with `D`.
* `ElementaryTower.snocLog`: `L(t)`, `t′ = u′/u` with `u ∈ F`, is an elementary tower over `F`.
* `hasElemAny_sub_deriv`, `hasElemAny_sub_logDeriv` (review M-3 (b)): subtracting a derivative, or
  a constant multiple of a logarithmic derivative, does not change elementary integrability (no
  hypothesis on the constants).
-/
namespace Risch

open Polynomial
open scoped Differential

universe u

/-- **Transport of `IsElementaryOver`** along an `F`-algebra map that commutes with the
derivations. -/
lemma IsElementaryOver.map {F L L' : Type*} [Field F] [Field L] [Field L'] [Algebra F L]
    [Algebra F L'] [Differential L] [Differential L'] (φ : L →ₐ[F] L') (hφ : ∀ x, φ (x′) = (φ x)′)
    {K : IntermediateField F L} {t : L} (ht : IsElementaryOver K t) :
    IsElementaryOver (K.map φ) (φ t) := by
  let ψ : K →+* K.map φ :=
    { toFun := fun x => ⟨φ x, ⟨x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun _ _ => Subtype.ext (map_mul φ _ _)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun _ _ => Subtype.ext (map_add φ _ _) }
  have hψ : ∀ x, ((ψ x : K.map φ) : L') = φ x := fun _ => rfl
  have hinj : Function.Injective ψ := fun x y h =>
    Subtype.ext (φ.toRingHom.injective (congrArg Subtype.val h : _))
  have hld : ∀ a : L, φ (Differential.logDeriv a) = Differential.logDeriv (φ a) := fun a => by
    simp only [Differential.logDeriv, map_div₀, hφ]
  rcases ht with ⟨p, hp0, hpt⟩ | ⟨u, hu, hut⟩ | ⟨ht0, u, hut⟩
  · refine Or.inl ⟨p.map ψ, (Polynomial.map_ne_zero_iff hinj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap (K.map φ) L').comp ψ = (φ : L →+* L').comp (algebraMap K L) := by
      ext x; rfl
    rw [this]
    have e := Polynomial.hom_eval₂ p (algebraMap K L) (φ : L →+* L') t
    rw [← Polynomial.aeval_def, hpt, map_zero] at e
    exact e.symm
  · refine Or.inr (Or.inl ⟨ψ u, fun h0 => hu (hinj (by rw [h0, map_zero])), ?_⟩)
    rw [hψ, ← hφ, hut, hld]
  · refine Or.inr (Or.inr ⟨fun h => ht0 (φ.toRingHom.injective (by simpa using h)),
      ψ u, ?_⟩)
    rw [hψ, ← hφ, ← hld, hut]

section Extend

variable {F L : Type u} [Field F] [Field L] [Differential F] [Differential L] [Algebra F L]
  [DifferentialAlgebra F L]

/-- **Adjoining one logarithm on top of an elementary tower**: `L(t)` with `t′ = u′/u`, `u ∈ F`,
is an elementary tower over `F`. -/
theorem ElementaryTower.snocLog (T : ElementaryTower F L) (u : F) (hu : u ≠ 0) :
    Nonempty (ElementaryTower F
      (MonomialExt L (C (algebraMap F L (Differential.logDeriv u))))) := by
  set E := MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))
  let φ : L →ₐ[F] E := IsScalarTower.toAlgHom F L E
  have hφ : ∀ x, φ (x′) = (φ x)′ := fun x => (DifferentialAlgebra.deriv_algebraMap x).symm
  have ht : (MonomialExt.t : E)′ = algebraMap F E (Differential.logDeriv u) := by
    rw [MonomialExt.deriv_t_of_eq_C rfl, ← IsScalarTower.algebraMap_apply]
  let gen : Fin (T.n + 1) → E := Fin.snoc (fun i => φ (T.gen i)) MonomialExt.t
  refine ⟨⟨T.n + 1, gen, fun i => ?_, ?_⟩⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Or.inr (Or.inl ⟨⟨algebraMap F E u, IntermediateField.algebraMap_mem _ _⟩,
        fun h0 => hu ((_root_.map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F E)).mp
          (congrArg Subtype.val h0)), ?_⟩)
      simp only [gen, Fin.snoc_last]
      rw [ht]
      exact (Differential.logDeriv_algebraMap u).symm
    · have himg : gen '' Set.Iio (Fin.castSucc i) = φ '' (T.gen '' Set.Iio i) := by
        ext y
        simp only [Set.mem_image, Set.mem_Iio, gen]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjl : j ≠ Fin.last T.n := fun h => by
            rw [h] at hj; exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
          exact ⟨T.gen j', ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj, rfl⟩, by
            rw [Fin.snoc_castSucc]⟩
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨Fin.castSucc j, Fin.castSucc_lt_castSucc_iff.mpr hj, by rw [Fin.snoc_castSucc]⟩
      simp only [gen, Fin.snoc_castSucc]
      rw [himg, ← IntermediateField.adjoin_map]
      exact (T.elementary i).map φ hφ
  · -- `F⟮gen⟯ = ⊤`
    set S := IntermediateField.adjoin F (Set.range gen)
    have hL : ∀ y : L, algebraMap L E y ∈ S := by
      intro y
      have hy : y ∈ IntermediateField.adjoin F (Set.range T.gen) := by rw [T.top]; trivial
      have hmap : φ y ∈ (IntermediateField.adjoin F (Set.range T.gen)).map φ := ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at hmap
      refine IntermediateField.adjoin.mono F _ _ ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fin.castSucc i, by simp [gen]⟩
    let C' : IntermediateField L E := S.toSubfield.toIntermediateField hL
    have hle : IntermediateField.adjoin L {(MonomialExt.t : E)} ≤ C' :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin F _ ⟨Fin.last T.n, by simp [gen]⟩)
    rw [MonomialExt.adjoin_t] at hle
    exact eq_top_iff.mpr fun z _ => hle IntermediateField.mem_top

end Extend

/-- **Subtracting a derivative** does not change elementary integrability. -/
theorem hasElemAny_sub_deriv {F : Type u} [Field F] [CharZero F] [Differential F] (f g : F) :
    HasElementaryIntegralAnyConstants F (f - g′) ↔ HasElementaryIntegralAnyConstants F f := by
  constructor
  · rintro ⟨L, i₁, i₂, i₃, i₄, hT, h, hh⟩
    exact ⟨L, i₁, i₂, i₃, i₄, hT, h + algebraMap F L g, by
      rw [Derivation.map_add, hh, DifferentialAlgebra.deriv_algebraMap, ← map_add, sub_add_cancel]⟩
  · rintro ⟨L, i₁, i₂, i₃, i₄, hT, h, hh⟩
    exact ⟨L, i₁, i₂, i₃, i₄, hT, h - algebraMap F L g, by
      rw [Derivation.map_sub, hh, DifferentialAlgebra.deriv_algebraMap, ← map_sub]⟩

theorem hasElemAny_add_logDeriv {F : Type u} [Field F] [Differential F] {f : F} (c u : F)
    (hc : c′ = 0) (hu : u ≠ 0) (h : HasElementaryIntegralAnyConstants F f) :
    HasElementaryIntegralAnyConstants F (f + c * Differential.logDeriv u) := by
  obtain ⟨L, _, _, _, _, ⟨T⟩, g, hg⟩ := h
  set E := MonomialExt L (C (algebraMap F L (Differential.logDeriv u)))
  obtain ⟨T'⟩ := T.snocLog u hu
  have ht : (MonomialExt.t : E)′ = algebraMap F E (Differential.logDeriv u) := by
    rw [MonomialExt.deriv_t_of_eq_C rfl, ← IsScalarTower.algebraMap_apply]
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ⟨T'⟩,
    algebraMap L E g + algebraMap F E c * MonomialExt.t, ?_⟩
  rw [Derivation.map_add, DifferentialAlgebra.deriv_algebraMap, hg, Derivation.leibniz, ht, DifferentialAlgebra.deriv_algebraMap, hc,
    map_zero, smul_zero, add_zero, smul_eq_mul, ← IsScalarTower.algebraMap_apply, map_add,
    map_mul, mul_comm]

/-- **Subtracting a constant multiple of a logarithmic derivative** does not change elementary
integrability (P10 design review, M-3 (b)). -/
theorem hasElemAny_sub_logDeriv {F : Type u} [Field F] [CharZero F] [Differential F] (f c u : F)
    (hc : c′ = 0) (hu : u ≠ 0) :
    HasElementaryIntegralAnyConstants F (f - c * Differential.logDeriv u) ↔
      HasElementaryIntegralAnyConstants F f := by
  constructor
  · intro h
    have := hasElemAny_add_logDeriv c u hc hu h
    rwa [sub_add_cancel] at this
  · intro h
    have := hasElemAny_add_logDeriv (-c) u (by rw [Derivation.map_neg, hc, neg_zero]) hu h
    rwa [neg_mul, ← sub_eq_add_neg] at this

end Risch
