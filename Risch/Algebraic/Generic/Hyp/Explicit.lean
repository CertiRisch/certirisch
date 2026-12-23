import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Algebraic.Generic.Hyp.Laurent
import Risch.Algebraic.Generic.Hyp.Places

universe u

/-!
# Generic declarations from `Explicit`

The declarations of `Risch.Hyp.Explicit` (ADR 0011 S2: the explicit places of `y² = P`) that do not depend on ℚ: no
ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer
(layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial Laurent HahnSeries
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

lemma order_nonneg_of {f : LaurentSeries C} (h : ∀ n : ℤ, n < 0 → f.coeff n = 0) :
    0 ≤ f.order := by
  by_cases hf : f = 0
  · rw [hf, HahnSeries.order_zero]
  by_contra hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hf (h _ (not_le.mp hlt))

lemma order_ofPowerSeries_nonneg (F : PowerSeries C) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ C F).order :=
  order_nonneg_of fun n hn => by
    rw [PowerSeries.coeff_coe, if_pos hn]

lemma order_ofPowerSeries_eq_zero {F : PowerSeries C} (hF : PowerSeries.constantCoeff F ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ C F).order = 0 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (order_ofPowerSeries_nonneg F)
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hF

/-- The parameter `t`. -/
noncomputable def T : LaurentSeries C := HahnSeries.single 1 1

lemma T_ne_zero : (T : LaurentSeries C) ≠ 0 := by
  rw [T]; exact HahnSeries.single_ne_zero one_ne_zero

/-- `κ : C[X] → C((t))`, `X ↦ t`. -/
noncomputable def kap : C[X] →ₐ[C] LaurentSeries C := Polynomial.aeval T

lemma kap_eq (q : C[X]) : kap q = HahnSeries.ofPowerSeries ℤ C (q : PowerSeries C) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n a =>
    rw [kap, aeval_monomial, Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
      map_mul, map_pow, HahnSeries.ofPowerSeries_X, T]
    rfl

lemma kap_ne_zero {q : C[X]} (hq : q ≠ 0) : kap q ≠ 0 := by
  rw [kap_eq, ne_eq, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective,
    Polynomial.coe_eq_zero_iff]
  exact hq

/-- At `x = α + t`: `p(α + t) = κ(taylor α p)`. -/
lemma aeval_shift (α : C) (p : C[X]) :
    Polynomial.aeval (algebraMap C (LaurentSeries C) α + T) p = kap (taylor α p) := by
  rw [taylor_apply, kap, aeval_comp]
  simp [add_comm]

lemma isTransc_shift (α : C) : IsTransc (algebraMap C (LaurentSeries C) α + T) := fun p hp => by
  rw [aeval_shift]
  exact kap_ne_zero fun h => hp (taylor_injective α (by rw [h, map_zero]))

/-- At `x = t⁻¹`: `p(t⁻¹) = κ(reverse p)·t^{−deg p}`. -/
lemma aeval_inv (p : C[X]) :
    Polynomial.aeval (T⁻¹ : LaurentSeries C) p = kap (reverse p) * T⁻¹ ^ p.natDegree := by
  let _ : Invertible (T⁻¹ : LaurentSeries C) := invertibleOfNonzero (inv_ne_zero T_ne_zero)
  have h := eval₂_reverse_mul_pow (algebraMap C (LaurentSeries C)) (T⁻¹ : LaurentSeries C) p
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, ← h, kap, aeval_def]

lemma isTransc_inv : IsTransc (T⁻¹ : LaurentSeries C) := fun p hp => by
  rw [aeval_inv]
  refine mul_ne_zero (kap_ne_zero fun h => hp ?_) (pow_ne_zero _ (inv_ne_zero T_ne_zero))
  have := coeff_zero_reverse p
  rw [h, Polynomial.coeff_zero, eq_comm, Polynomial.leadingCoeff_eq_zero] at this
  exact this

lemma ld_T : ld (T : LaurentSeries C) = 1 := by
  ext n
  rw [ld, Laurent.coeff_derivative, T, HahnSeries.coeff_single, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma ld_shift (α : C) : ld (algebraMap C (LaurentSeries C) α + T) = 1 := by
  rw [ld_add, ld_C, ld_T, zero_add]

lemma ofPS_coe_constantCoeff (q : C[X]) :
    PowerSeries.constantCoeff (q : PowerSeries C) = q.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

end Risch.Hyp
