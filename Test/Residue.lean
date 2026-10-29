import Risch.Rational.Residue

/-!
# Sanity tests for `residue` (approved 2026-10-29)

Each test fails for a vacuous or wrong definition:
1. `res(1/x, 0) = 1` (fails for the zero definition);
2. `res(1/x, 1) = 0` (not a pole);
3. `res(1/(x − 1), 1) = 1` and `res(1/(x − 1), −1) = 0` (fails if the
   translation goes the wrong way);
4. `res(1/x², 0) = 0` (a double pole: fails for "leading Laurent coefficient");
5. `res(1/(x² − 1), ±1) = ±1/2` (the `p(a)/q′(a)` formula of lemma-map RAT-5);
6. `res(x³, a) = 0` (a polynomial has no residue).

Stated over a generic `K` of characteristic 0 (ADR 0003 §4, policy 1) and
specialized to `ℚ` at the end.
-/

namespace Risch.Residue.Test

open Polynomial

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- 1. `res(1/x, 0) = 1`. -/
theorem residue_inv_X_zero : residue (RatFunc.X : RatFunc K)⁻¹ 0 = 1 := by
  have h := residue_div_X_sub_C (K := K) 1 1 (a := 0) (by simp)
  simpa [RatFunc.algebraMap_X] using h

/-- 2. `res(1/x, 1) = 0`. -/
theorem residue_inv_X_one : residue (RatFunc.X : RatFunc K)⁻¹ 1 = 0 := by
  have h := residue_eq_zero_of_eval_ne_zero (K := K) 1 X (a := 1) (by simp)
  simpa [RatFunc.algebraMap_X] using h

/-- 3a. `res(1/(x − 1), 1) = 1`. -/
theorem residue_inv_X_sub_one_one :
    residue (RatFunc.X - RatFunc.C 1 : RatFunc K)⁻¹ 1 = 1 := by
  have h := residue_div_X_sub_C (K := K) 1 1 (a := 1) (by simp)
  simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h

/-- 3b. `res(1/(x − 1), −1) = 0`. -/
theorem residue_inv_X_sub_one_neg_one [CharZero K] :
    residue (RatFunc.X - RatFunc.C 1 : RatFunc K)⁻¹ (-1) = 0 := by
  have h := residue_eq_zero_of_eval_ne_zero (K := K) 1 (X - C 1) (a := -1) (by norm_num)
  simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h

/-- 4. `res(1/x², 0) = 0`. -/
theorem residue_inv_X_sq_zero : residue (RatFunc.X ^ 2 : RatFunc K)⁻¹ 0 = 0 := by
  have h := residue_div_X_sub_C_pow_succ (K := K) 1 1 (a := 0) 1 (by simp)
  simpa [RatFunc.algebraMap_X] using h

/-- 5a. `res(1/(x² − 1), 1) = 1/2`. -/
theorem residue_inv_X_sq_sub_one_one [CharZero K] :
    residue (RatFunc.X ^ 2 - 1 : RatFunc K)⁻¹ 1 = 1 / 2 := by
  have h := residue_div_X_sub_C (K := K) 1 (X + C 1) (a := 1) (by norm_num)
  rw [show (ι 1 / (ι (X - C 1) * ι (X + C 1)) : RatFunc K) = (RatFunc.X ^ 2 - 1)⁻¹ by
    simp only [map_one, map_sub, map_add, RatFunc.algebraMap_X]
    rw [one_div]
    ring] at h
  rw [h]
  norm_num

/-- 5b. `res(1/(x² − 1), −1) = −1/2`. -/
theorem residue_inv_X_sq_sub_one_neg_one [CharZero K] :
    residue (RatFunc.X ^ 2 - 1 : RatFunc K)⁻¹ (-1) = -1 / 2 := by
  have h := residue_div_X_sub_C (K := K) 1 (X - C 1) (a := -1) (by norm_num)
  rw [show (ι 1 / (ι (X - C (-1)) * ι (X - C 1)) : RatFunc K) = (RatFunc.X ^ 2 - 1)⁻¹ by
    simp only [map_one, map_sub, RatFunc.algebraMap_X, map_neg]
    rw [one_div]
    ring] at h
  rw [h]
  norm_num

/-- 6. `res(x³, a) = 0`. -/
theorem residue_X_pow_three (a : K) : residue (RatFunc.X ^ 3 : RatFunc K) a = 0 := by
  have h := residue_eq_zero_of_eval_ne_zero (K := K) (X ^ 3) 1 (a := a) (by simp)
  simpa [RatFunc.algebraMap_X] using h

/-! ## `residue_deriv_eq_zero` in use

The ADR's originally planned proof that `1/x` is not a derivative:
`res(g′, 0) = 0` but `res(1/x, 0) = 1`. -/

section Deriv

open scoped Differential Risch

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

theorem inv_X_not_deriv_via_residue : ¬ ∃ g : RatFunc K, g′ = RatFunc.X⁻¹ := by
  rintro ⟨g, hg⟩
  have h := residue_deriv_eq_zero g 0
  rw [hg, residue_inv_X_zero] at h
  exact one_ne_zero h

end Deriv

/-! ## Specialization to `ℚ` -/

example := residue_inv_X_zero (K := ℚ)
example := residue_inv_X_one (K := ℚ)
example := residue_inv_X_sub_one_one (K := ℚ)
example := residue_inv_X_sub_one_neg_one (K := ℚ)
example := residue_inv_X_sq_zero (K := ℚ)
example := residue_inv_X_sq_sub_one_one (K := ℚ)
example := residue_inv_X_sq_sub_one_neg_one (K := ℚ)
example := residue_X_pow_three (K := ℚ)

section

open scoped Differential Risch

local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

example := inv_X_not_deriv_via_residue (K := ℚ)

end

end Risch.Residue.Test
