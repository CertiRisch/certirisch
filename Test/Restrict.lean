import Risch.DifferentialAlgebra.Restrict
import Risch.DifferentialAlgebra.MonomialExt
import Risch.DifferentialAlgebra.Monomial

/-!
# Sanity tests for `restrictDifferential` (ADR 0004, S6, T9)

* on a **proper** subfield: `B = ℚ(x)⟮t₁⟯ ⊊ L₂ = ℚ(x)(t₁)(t₂)` (`t₁ = log x`,
  `t₂ = log log x`) is closed under `D` (`adjoin_deriv_mem`), `B ≠ ⊤`, and
  the restricted derivation sends `t₁` to `1/x`, so it is not zero;
* agreement with Mathlib's instance on a finite-dimensional field (`⊥`).
-/

namespace Risch.Restrict.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

noncomputable def η₁ : F[X] := Polynomial.C (RatFunc.X⁻¹)
abbrev L₁ := MonomialExt F η₁
noncomputable def η₂ : L₁[X] :=
  Polynomial.C (algebraMap F L₁ (RatFunc.X⁻¹) * (MonomialExt.t : L₁)⁻¹)
abbrev L₂ := MonomialExt L₁ η₂

/-- `t₁` inside `L₂`. -/
noncomputable def t₁ : L₂ := algebraMap L₁ L₂ MonomialExt.t

lemma t₁_deriv : t₁′ = algebraMap F L₂ RatFunc.X⁻¹ := by
  rw [t₁, deriv_algebraMap, MonomialExt.deriv_t_of_eq_C (η := η₁) rfl,
    ← IsScalarTower.algebraMap_apply]

noncomputable abbrev B : IntermediateField F L₂ := IntermediateField.adjoin F {t₁}

lemma hB : ∀ y ∈ B, y′ ∈ B :=
  adjoin_deriv_mem {t₁} fun s hs => by
    rw [Set.mem_singleton_iff.mp hs, t₁_deriv]
    exact IntermediateField.algebraMap_mem _ _

/-- `B` is a proper subfield: `t₂ ∉ B`. -/
example : B ≠ ⊤ := by
  intro htop
  have hle : B ≤ (IsScalarTower.toAlgHom F L₁ L₂).fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨MonomialExt.t, rfl⟩
  have ht₂ : (MonomialExt.t : L₂) ∈ (IsScalarTower.toAlgHom F L₁ L₂).fieldRange :=
    hle (htop ▸ IntermediateField.mem_top)
  obtain ⟨y, hy⟩ := ht₂
  exact not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := L₁) η₂) ⟨y, hy⟩

/-- The restricted derivation sends `t₁` to `1/x`: not the zero derivation. -/
example : letI := restrictDifferential B hB
    (((⟨t₁, IntermediateField.mem_adjoin_simple_self _ _⟩ : B)′ : B) : L₂) ≠ 0 := by
  rw [coe_restrictDifferential_deriv, t₁_deriv]
  exact (_root_.map_ne_zero _).mpr (inv_ne_zero RatFunc.X_ne_zero)

/-- Agreement with Mathlib's instance on a finite-dimensional intermediate field. -/
example (hB0 : ∀ y ∈ (⊥ : IntermediateField F L₂), y′ ∈ (⊥ : IntermediateField F L₂)) :
    restrictDifferential (⊥ : IntermediateField F L₂) hB0 =
      Differential.differentialFiniteDimensional F (⊥ : IntermediateField F L₂) :=
  restrictDifferential_eq_finiteDimensional _ hB0

end Risch.Restrict.Test
