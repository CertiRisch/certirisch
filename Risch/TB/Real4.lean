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

/-- `F_p ⊆ ℂ(φ₀(level))`: `X` and every visited value lie in the realization's field. -/
theorem RI.Fv_le_Ev {s : StC K} (I : RI φ κ'' S e₀ s) : Fv κ'' S e₀ s ≤ Ev I.φ₀ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (rfl | ⟨pv, hpv, rfl⟩)
  · rw [← I.hx]; exact mem_Ev _ _
  · exact I.hE pv hpv

end L4

section L5pre

variable {z₀ : ℂ}

/-- The logarithmic derivative of a radical product in `M z₀`. -/
theorem deriv_zprod {m : ℕ} (a : Fin m → ℤ) (ρ : Fin m → M z₀) (hρ : ∀ j, ρ j ≠ 0) :
    (∏ j, ρ j ^ a j) ≠ 0 ∧ (∏ j, ρ j ^ a j)′ = (∏ j, ρ j ^ a j) * ∑ j, (a j : M z₀) * ((ρ j)′ / ρ j) := by
  have key : ∀ s : Finset (Fin m), (∏ j ∈ s, ρ j ^ a j) ≠ 0 ∧
      (∏ j ∈ s, ρ j ^ a j)′ = (∏ j ∈ s, ρ j ^ a j) * ∑ j ∈ s, (a j : M z₀) * ((ρ j)′ / ρ j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨h0, h1⟩ := ih
      have hp : ρ i ^ a i ≠ 0 := zpow_ne_zero _ (hρ i)
      have hzp : (ρ i ^ a i)′ = ρ i ^ a i * ((a i : M z₀) * ((ρ i)′ / ρ i)) := by
        rcases Int.eq_nat_or_neg (a i) with ⟨k, hk | hk⟩
        · rw [hk, zpow_natCast, Derivation.leibniz_pow, smul_eq_mul]
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            field_simp [hρ i]
            push_cast; ring
        · rw [hk, zpow_neg, zpow_natCast, Derivation.leibniz_inv, Derivation.leibniz_pow,
            smul_eq_mul, smul_eq_mul]
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            field_simp [hρ i]
            push_cast; ring
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine ⟨mul_ne_zero hp h0, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, hzp]
      ring
  exact key Finset.univ

/-- **A radical relation in `M z₀`**: if `ŷ′/ŷ = Σ (aⱼ/M)·ρⱼ′/ρⱼ`, then `ŷᴹ = c · Π ρⱼ^{aⱼ}` for a
constant `c`. -/
theorem pow_eq_const_mul_zprod {m : ℕ} (a : Fin m → ℤ) (ρ : Fin m → M z₀) (hρ : ∀ j, ρ j ≠ 0)
    {N : ℕ} (hM : N ≠ 0) {y : M z₀}
    (hy : y′ = (∑ j, ((a j : ℚ) / N : ℚ) * ((ρ j)′ / ρ j)) * y) :
    ∃ γ : ℂ, y ^ N = cc z₀ γ * ∏ j, ρ j ^ a j := by
  obtain ⟨hR0, hR⟩ := deriv_zprod a ρ hρ
  refine const_ratio hR0 ?_
  obtain ⟨M', rfl⟩ : ∃ M', N = M' + 1 := ⟨N - 1, by omega⟩
  rw [Derivation.leibniz_pow, smul_eq_mul, hy, hR]
  simp only [Nat.add_sub_cancel]
  have hsum : ((M' + 1 : ℕ) : M z₀) * ∑ j, (((a j : ℚ) / (M' + 1 : ℕ) : ℚ) : M z₀) * ((ρ j)′ / ρ j) =
      ∑ j, (a j : M z₀) * ((ρ j)′ / ρ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hM0 : ((M' + 1 : ℕ) : M z₀) ≠ 0 := by
      have : ((M' + 1 : ℕ) : M z₀) = algebraMap ℂ (M z₀) ((M' + 1 : ℕ) : ℂ) := by simp
      rw [this]; exact (_root_.map_ne_zero _).mpr (by exact_mod_cast Nat.succ_ne_zero M')
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp
  rw [← hsum]
  push_cast
  ring

/-- **Algebraic over `F_p`**: a radical relation with constant factor over a field containing the
radicals makes `ŷ` algebraic over it. -/
theorem isAlgebraic_of_pow {E : IntermediateField ℂ (M z₀)} {y : M z₀} {N : ℕ} (hM : N ≠ 0) {w : M z₀}
    (hw : w ∈ E) (h : y ^ N = w) : IsAlgebraic E y := by
  refine ⟨Polynomial.X ^ N - Polynomial.C ⟨w, hw⟩, ?_, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hM) _
  · simp [h]

end L5pre

end Risch.TB.R3
