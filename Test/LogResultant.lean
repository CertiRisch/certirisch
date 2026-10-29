import Risch.Rational.LogResultant
import Risch.Rational.NoRootMod

/-!
# Sanity tests for `rationalLogPart` and `logResultant`

* `rationalLogPart (1/x) = 1/x ≠ 0`: the definition is not identically `0`;
* `rationalLogPart (1/x²) = 0` (`1/x² = (−1/x)′`) and `rationalLogPart x = 0`
  (`x` is a polynomial): derivatives and polynomials are dropped;
* `logResultant (2x/(x² − 2)) = −8(z − 1)²`, which splits over `ℚ`;
* negative control: `logResultant (1/(x² − 2)) = 1 − 8z²`, which does not.

The resultants are computed by the executable `Poly.rtResultant` in the
kernel and transferred with `toPoly_rtResultant`.
-/

namespace Risch.LogResultant.Test

open Polynomial
open scoped Differential Risch
open CompPoly.CPolynomial (toPoly_mul toPoly_sub toPoly_pow C_toPoly X_toPoly toPoly_one)

local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)

theorem rationalLogPart_inv_X : rationalLogPart (ι 1 / ι X) = ι 1 / ι X :=
  rationalLogPart_eq (g := 0) (P := 0) irreducible_X.squarefree (by simp) (by simp)

/-- Negative control: not identically `0`. -/
example : rationalLogPart (ι 1 / ι X) ≠ 0 := by
  rw [rationalLogPart_inv_X, map_one, one_div]
  exact inv_ne_zero (RatFunc.algebraMap_ne_zero X_ne_zero)

theorem rationalLogPart_inv_X_sq : rationalLogPart (ι 1 / ι (X ^ 2)) = 0 := by
  have hX := RatFunc.algebraMap_ne_zero (X_ne_zero (R := ℚ))
  have h := rationalLogPart_eq (f := ι 1 / ι (X ^ 2)) (g := ι (-1) / ι X) (P := 0) (A := 0)
    (D := 1) squarefree_one (by simp) (by
      rw [deriv_div_algebraMap _ X_ne_zero]
      simp only [derivative_one, neg_zero, map_zero, zero_mul, derivative_X,
        map_one, mul_one, zero_sub, map_pow, map_neg, add_zero, zero_div]
      field_simp)
  simpa using h

theorem rationalLogPart_X : rationalLogPart (ι X) = 0 := by
  have h := rationalLogPart_eq (f := ι X) (g := 0) (P := X) (A := 0) (D := 1) squarefree_one
    (by simp) (by simp)
  simpa using h

lemma squarefree_X_sq_sub_two : Squarefree (X ^ 2 - C 2 : ℚ[X]) := by
  refine Separable.squarefree ((separable_def _).mpr ⟨C (-1 / 2), C (1 / 4) * X, ?_⟩)
  refine Polynomial.funext fun r => ?_
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_add, eval_mul,
    eval_sub, eval_pow, eval_C, eval_X, eval_one]
  norm_num; ring

lemma monic_X_sq_sub_two : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C _ two_ne_zero

lemma degree_X_sq_sub_two : (X ^ 2 - C 2 : ℚ[X]).degree = 2 := by
  rw [degree_X_pow_sub_C two_pos]; rfl

/-- `∫ 2x/(x² − 2) = log(x² − 2)`: `R(z) = −8(z − 1)²`. -/
theorem logResultant_two_X_div : logResultant (ι (C 2 * X) / ι (X ^ 2 - C 2)) =
    C (-8) * (X - C 1) ^ 2 := by
  have hcop : IsCoprime (C 2 * X : ℚ[X]) (X ^ 2 - C 2) :=
    ⟨C (1 / 4) * X, -C (1 / 2), Polynomial.funext fun r => by
      simp only [eval_add, eval_mul, eval_neg, eval_sub, eval_pow, eval_C, eval_X, eval_one]
      ring⟩
  rw [logResultant_eq (g := 0) (P := 0) squarefree_X_sq_sub_two
    (by rw [degree_X_sq_sub_two, degree_C_mul_X two_ne_zero]; decide) hcop monic_X_sq_sub_two
    (by simp)]
  have h := Poly.toPoly_rtResultant (CompPoly.CPolynomial.C 2 * CompPoly.CPolynomial.X : Poly ℚ)
    (CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C 2) (by
      simp only [toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly]
      rw [natDegree_C_mul_X _ two_ne_zero, natDegree_X_pow_sub_C]; decide)
  have hv : Poly.rtResultant (CompPoly.CPolynomial.C 2 * CompPoly.CPolynomial.X : Poly ℚ)
      (CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C 2) =
      CompPoly.CPolynomial.C (-8) * (CompPoly.CPolynomial.X - 1) ^ 2 := by decide +kernel
  simp only [hv, toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly, toPoly_one] at h
  rw [← h, C_1]

example : (logResultant (ι (C 2 * X) / ι (X ^ 2 - C 2))).Splits := by
  rw [logResultant_two_X_div]
  exact ((Splits.X_sub_C 1).pow 2).C_mul _

/-- `∫ 1/(x² − 2)` needs `√2`: `R(z) = 1 − 8z²`. -/
theorem logResultant_one_div : logResultant (ι 1 / ι (X ^ 2 - C 2)) = 1 - C 8 * X ^ 2 := by
  rw [logResultant_eq (g := 0) (P := 0) squarefree_X_sq_sub_two
    (by rw [degree_X_sq_sub_two, degree_one]; decide) isCoprime_one_left monic_X_sq_sub_two
    (by simp)]
  have h := Poly.toPoly_rtResultant (1 : Poly ℚ)
    (CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C 2) (by
      simp only [toPoly_one, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly]
      rw [natDegree_X_pow_sub_C, natDegree_one]; decide)
  have hv : Poly.rtResultant (1 : Poly ℚ)
      (CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C 2) =
      1 - CompPoly.CPolynomial.C 8 * CompPoly.CPolynomial.X ^ 2 := by decide +kernel
  simp only [hv, toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly, toPoly_one] at h
  rw [← h]

/-- Negative control: `1 − 8z²` has no rational root (certified by a prime
with no root modulo it, `Poly.noRootPrime_spec`), so it does not split. -/
example : ¬ (logResultant (ι 1 / ι (X ^ 2 - C 2))).Splits := by
  rw [logResultant_one_div]
  intro hs
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
    intro h
    have h2 : (1 - C 8 * X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    exact absurd (natDegree_eq_of_degree_eq_some h) (by rw [h2]; decide))
  have hv : Poly.noRootPrime
      (1 - CompPoly.CPolynomial.C 8 * CompPoly.CPolynomial.X ^ 2 : Poly ℚ) = some 3 := by
    decide +kernel
  have := Poly.noRootPrime_spec hv a
  simp only [toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly, toPoly_one] at this
  exact this ha

end Risch.LogResultant.Test
