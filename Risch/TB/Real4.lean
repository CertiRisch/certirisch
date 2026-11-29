import Risch.TB.Real3
import Risch.TB.Pure
import Risch.Const.UniqK

/-!
# ADR 0055 stage 2b-ii: L4, the realization's field

The field `Ev φ₀ = ℂ(φ₀(level))` of a realization (L3's `RI`) is closed under the derivation of
`M z₀`; with the restricted derivation its constants are `ℂ`, and `φ₀` is a `RealizationK` of the
descended tower into it (`RI.realizationK`). So the realized generators are algebraically independent
over `ℂ` (`RealizationK.algebraicIndependent`, on a regular `T₀`) and `Ev φ₀` is the model
(`RealizationK.equivModel`), where L2's purity applies.
-/

namespace Risch.TB.R3

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

section L4

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

/-- `Ev φ₀` is closed under the derivation. -/
theorem Ev_deriv_mem {n : ℕ} {T₀ : TowerK K₀ n} {φ₀ : LvlK K₀ n →+* M z₀}
    (hD : ∀ a, φ₀ (T₀.D a) = (φ₀ a)′) : ∀ y ∈ Ev φ₀, y′ ∈ Ev φ₀ := by
  let _ : Differential ℂ := ⟨0⟩
  have : DifferentialAlgebra ℂ (M z₀) := ⟨fun c => by
    show (algebraMap ℂ (M z₀) c)′ = algebraMap ℂ (M z₀) ((0 : Derivation ℤ ℂ ℂ) c)
    rw [const_deriv, Derivation.zero_apply, map_zero]⟩
  exact adjoin_deriv_mem _ fun s ⟨a, ha⟩ => ha ▸ hD a ▸ mem_Ev φ₀ _

/-- **L4. The realization as a `RealizationK`** of the descended tower into `Ev φ₀` (constants
`ℂ`), when the constants are read through `κ : K₀ →+* ℂ`. -/
theorem RI.realizationK {s : StC K} (I : RI φ κ'' S e₀ s) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = cc z₀ (κ c)) :
    letI := restrictDifferential (Ev I.φ₀) (Ev_deriv_mem I.hD)
    ∃ ρ : RealizationK I.T₀ ℂ (Ev I.φ₀), ∀ a, ((ρ.ρ a : Ev I.φ₀) : M z₀) = I.φ₀ a := by
  let _ := restrictDifferential (Ev I.φ₀) (Ev_deriv_mem I.hD)
  let ρ : LvlK K₀ s.n →+* Ev I.φ₀ := I.φ₀.codRestrict (Ev I.φ₀).toSubalgebra.toSubsemiring (mem_Ev I.φ₀)
  refine ⟨⟨ρ, κ, fun c => Subtype.ext ?_, fun a => Subtype.ext ?_, fun c => Subtype.ext ?_,
    fun y hy => ?_, ?_⟩, fun a => rfl⟩
  · show I.φ₀ (LvlK.cst s.n c) = algebraMap ℂ (M z₀) (κ c)
    rw [I.hc, hκ]
  · show I.φ₀ (I.T₀.D a) = (I.φ₀ a)′
    exact I.hD a
  · show (algebraMap ℂ (M z₀) c)′ = 0
    exact const_deriv z₀ c
  · obtain ⟨γ, hγ⟩ := constants (𝕜 := ℂ) z₀ (y : M z₀) (by simpa using congrArg Subtype.val hy)
    exact ⟨γ, Subtype.ext hγ⟩
  · apply IntermediateField.map_injective (Ev I.φ₀).val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨ρ a, ⟨a, rfl⟩, rfl⟩

end L4

end Risch.TB.R3
