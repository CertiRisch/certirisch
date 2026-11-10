import Risch.G0K.Answer
import Risch.G0.Answer
import Risch.Tower.Realization
import Risch.Tower.MapDeriv
import Risch.Tower.Regular

/-!
# ADR 0012, stage S3: K2, realizations exist for every embedding (signed off as at `5a759ea`)

For a checked parametrization and an embedding `σ : K →+* C` into an algebraically closed `C` of
characteristic 0: the model is `C(s)` with `d/ds`, rescaled to `Scaled C(s) W⁻¹` with
`W = σ(X)′(s)` (ADR 0009's D7), so that `x = σX(s)` has `x′ = 1`. Then `ρ` is `σ` on coefficients
with `t ↦ s`, `ev = ρ ∘ (x ↦ X)`, and `y = ρ(Y)`. The constants of `C(s)` are `C` (`MO_constants`
for the base tower over `C`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.G0K

open Risch Risch.G0 Polynomial
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `x ↦ X` on level 0 over `K`, as a ring hom, for a non-constant `X`. -/
noncomputable def substHomK (X : LvlK K 0) (hX : 1 ≤ degXK X) : LvlK K 0 →+* LvlK K 0 where
  toFun := substK X
  map_one' := toRK_injective (by rw [toRK_subst X _ hX, map_one, map_one])
  map_mul' a b := toRK_injective (by simp only [toRK_subst X _ hX, map_mul])
  map_zero' := toRK_injective (by rw [toRK_subst X _ hX, map_zero, map_zero])
  map_add' a b := toRK_injective (by simp only [toRK_subst X _ hX, map_add])

lemma substK_x (X : LvlK K 0) (hX : 1 ≤ degXK X) : substK X (LvlK.x 0) = X := by
  apply toRK_injective
  rw [toRK_subst X _ hX, toRK_x, substRF_X]

lemma substK_const (X : LvlK K 0) (hX : 1 ≤ degXK X) (c : K) :
    substK X (LvlK.const c) = LvlK.const c := by
  apply toRK_injective
  rw [toRK_subst X _ hX, toRK_const, substRF_C]

section Model

variable (C : Type u) [Field C] [CharZero C]

/-- `d/dX` is `monomialDerivation 1` over constants with the zero derivation. -/
lemma ratDeriv_eq_monomialDeriv {F : Type*} [Field F] (f : RatFunc F) :
    letI : Differential F := ⟨0⟩
    ratDeriv f = monomialDeriv 1 f := by
  let _ : Differential F := ⟨0⟩
  have : Fact (∀ c : F, c′ = 0) := ⟨fun _ => rfl⟩
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl

/-- The constants of `C(s)` with `d/ds` are `C`. -/
lemma ratFunc_constants (y : RatFunc C) (hy : ratDeriv y = 0) : ∃ c, RatFunc.C c = y := by
  let _ : Differential C := ⟨0⟩
  obtain ⟨c, hc⟩ := MO_constants C Tower.base IsRegularTower.base (show MO C 0 from y) (by
    change monomialDerivation (1 : RatFunc C) y = 0
    rw [monomialDerivation_apply, ← ratDeriv_eq_monomialDeriv]
    exact hy)
  exact ⟨c, hc⟩

/-- `σ` on coefficients, `t ↦ s`. -/
noncomputable def ρS (σ : K →+* C) : LvlK K 0 →+* RatFunc C := (ratFuncMap σ).comp toRK

lemma ρS_D (σ : K →+* C) (h : LvlK K 0) :
    ρS C σ ((TowerK.base : TowerK K 0).D h) = ratDeriv (ρS C σ h) := by
  have h1 := toRK_D h
  simp only [ρS, RingHom.comp_apply]
  rw [h1]
  change ratFuncMap σ (ratDeriv (toRK h)) = _
  rw [ratDeriv_eq_monomialDeriv, ratDeriv_eq_monomialDeriv]
  let _ : Differential K := ⟨0⟩
  let _ : Differential C := ⟨0⟩
  rw [ratFuncMap_monomialDeriv σ (fun k => by change σ 0 = 0; exact map_zero σ), map_one]

lemma adjoin_ρS (σ : K →+* C) : IntermediateField.adjoin C (Set.range (ρS C σ)) = ⊤ := by
  let A := IntermediateField.adjoin C (Set.range (ρS C σ))
  have h := subfield_eq_top_of_C_X A.toSubfield
    (fun k => by
      have : algebraMap C (RatFunc C) k ∈ A := A.algebraMap_mem k
      rwa [RatFunc.algebraMap_eq_C] at this)
    (by
      have : ρS C σ (LvlK.x 0) ∈ A := IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
      simpa [ρS, toRK_x, ratFuncMap_X] using this)
  exact IntermediateField.toSubfield_injective (h.trans IntermediateField.top_toSubfield.symm)

lemma gen_scaled {L : Type u} [Field L] [Algebra C L] (w : L) {M : Type*} [Field M]
    {ρ : M →+* L} (h : IntermediateField.adjoin C (Set.range ρ) = ⊤) :
    IntermediateField.adjoin C (Set.range ((Scaled.toS w).comp ρ)) = ⊤ := by
  have h1 := adjoin_image (RingEquiv.refl C) (Scaled.ringEquiv w).symm (fun _ => rfl)
    (Set.range ρ)
  rw [h] at h1
  have h2 : Set.range ((Scaled.toS w).comp ρ) = (Scaled.ringEquiv w).symm '' Set.range ρ :=
    Set.range_comp (Scaled.ringEquiv w).symm ρ
  rw [h2]
  apply SetLike.coe_injective
  rw [h1]
  simp only [IntermediateField.coe_top, Set.image_univ, EquivLike.range_eq_univ]

end Model

/-- **K2 (non-vacuity), for every embedding** (ADR 0012, signed off). -/
theorem exists_origRealizationK [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (σ : K →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (R : OrigRealizationK inp C L), ∀ c : K, R.ρ (LvlK.const c) = algebraMap C L (σ c) := by
  obtain ⟨hn, hrad, hcoord, hdeg⟩ := checkParamK_iff.mp hc
  have hX : 1 ≤ degXK w.X := hdeg ▸ hn
  let _ : Differential (RatFunc C) := ⟨ratDerivation⟩
  have hd : ∀ z : RatFunc C, z′ = ratDeriv z := fun _ => rfl
  set W := ρS C σ ((TowerK.base : TowerK K 0).D w.X)
  have hW : W ≠ 0 := by
    intro h0
    have h0' : ratDeriv (ρS C σ w.X) = 0 := by rw [← ρS_D]; exact h0
    obtain ⟨c, hc'⟩ := ratFunc_constants C _ h0'
    have h1 := natDegree_ratFuncMap σ (toRK w.X)
    change max (ρS C σ w.X).num.natDegree (ρS C σ w.X).denom.natDegree = _ at h1
    rw [← hc', RatFunc.num_C, RatFunc.denom_C, natDegree_C, natDegree_one, ← degXK_eq] at h1
    omega
  let φ : LvlK K 0 →+* Scaled (RatFunc C) W⁻¹ := (Scaled.toS W⁻¹).comp (ρS C σ)
  let ev : LvlK K 0 →+* Scaled (RatFunc C) W⁻¹ := φ.comp (substHomK w.X hX)
  have hev : ∀ g, ev g = φ (substK w.X g) := fun _ => rfl
  refine ⟨Scaled (RatFunc C) W⁻¹, inferInstance, inferInstance, inferInstance,
    { ρ := φ
      ev := ev
      y := φ w.Y
      x_deriv := ?_
      rad := ?_
      coord := ?_
      agree := fun c => by rw [hev, substK_const _ hX]
      const := Scaled.const_of _ (fun c => by
        rw [hd, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap,
          derivative_C, map_zero])
      constants := Scaled.constants_of (inv_ne_zero hW) (fun z hz => by
        obtain ⟨c, hc'⟩ := ratFunc_constants C z hz
        exact ⟨c, by rw [RatFunc.algebraMap_eq_C, hc']⟩)
      gen := gen_scaled C _ (adjoin_ρS C σ) }, fun c => ?_⟩
  · rw [hev, substK_x _ hX]
    apply Scaled.val_injective
    change W⁻¹ * (ρS C σ w.X)′ = 1
    rw [hd, ← ρS_D, inv_mul_cancel₀ hW]
  · rw [← map_pow, hev, hrad]
  · have h := congrArg φ hcoord
    rw [evalCoordK, map_list_sum, List.map_map] at h
    rw [← h]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, map_mul, map_pow, hev]
  · change Scaled.of (ratFuncMap σ (toRK (LvlK.const c))) = Scaled.of (algebraMap C (RatFunc C) (σ c))
    rw [toRK_const, ratFuncMap_C, RatFunc.algebraMap_eq_C]

end Risch.G0K
