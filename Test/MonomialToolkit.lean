import Risch.Monomial.Lift
import Risch.Rational.LogDeriv

/-!
# Sanity tests for the monomial toolkit (ADR 0004, T5)

* the pole-order lemma at the normal `p = x` for `d/dx` over `ℚ`: `1/x` (order
  1) has derivative `−1/x²` (order 2);
* negative control: for `t′ = t`, `p = t` is not normal, and `1/t` has
  derivative `−1/t`, still of order 1, so normality is needed;
* the S5 control moved from T4: `1/x²` is not the logarithmic derivative of a
  `ℚ(x)`-radical (logarithmic derivatives have at most simple poles).
-/

namespace Risch.MonomialToolkit.Test

open Polynomial IsDedekindDomain WithZero
open scoped Differential Risch

local notation "F" => RatFunc ℚ
local notation "ι" => algebraMap ℚ[X] F

lemma νX_inv : valuationAt irreducible_X (RatFunc.X⁻¹ : F) = exp (1 : ℤ) := by
  rw [map_inv₀, ← RatFunc.algebraMap_X, valuation_algebraMap_self, ← exp_neg, neg_neg]

/-- At the normal `x`, `1/x` has a pole of order 1 and `(1/x)′` of order 2. -/
example : valuationAt irreducible_X
    (monomialDerivation (ι (C 1)) (RatFunc.X⁻¹ : F)) = exp (2 : ℤ) := by
  have hn : ¬ (X : ℚ[X]) ∣ Differential.implicitDeriv (C 1) X := by
    rw [Differential.implicitDeriv_X, X_dvd_iff, coeff_C_zero]
    exact one_ne_zero
  have := valuation_deriv_of_pole irreducible_X (C 1) hn (x := RatFunc.X⁻¹) (r := 0)
    (by rw [νX_inv]; norm_num)
  simpa using this

/-- Negative control: for `t′ = t`, `t` is not normal, and the pole order of
`1/t` does not grow: `(1/t)′ = −1/t`. -/
example : valuationAt irreducible_X
    (monomialDerivation (ι (C 1 * X)) (RatFunc.X⁻¹ : F)) = exp (1 : ℤ) := by
  have h : monomialDerivation (ι (C 1 * X)) (RatFunc.X⁻¹ : F) = -RatFunc.X⁻¹ := by
    rw [Derivation.leibniz_inv, monomialDerivation_X]
    simp only [map_one, one_mul, RatFunc.algebraMap_X, smul_eq_mul]
    field_simp [RatFunc.X_ne_zero]
  rw [h, Valuation.map_neg, νX_inv]

/-- The S5 control moved from T4: `1/x²` is not the logarithmic derivative
of a `ℚ(x)`-radical, although it is a derivative (`−(1/x)′`). -/
example : ¬ IsLogDerivRadical (1 / RatFunc.X ^ 2 : F) := by
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ y : F, y′ = monomialDerivation (ι (C 1)) y := by
    intro y
    rw [show ι (C 1) = 1 by simp, monomialDerivation_one]
    rfl
  have hn' : ¬ (X : ℚ[X]) ∣ Differential.implicitDeriv (C 1) X := by
    rw [Differential.implicitDeriv_X, X_dvd_iff, coeff_C_zero]
    exact one_ne_zero
  obtain ⟨e, he⟩ := exists_valuation_eq_exp irreducible_X hv
  have h1 := valuation_logDeriv_sub_le_one irreducible_X (C 1) hv he
  have h2 := valuation_logDeriv_self irreducible_X (C 1) hn'
  rw [RatFunc.algebraMap_X] at h1 h2
  have he1 : valuationAt irreducible_X (e : F) ≤ 1 := by
    rw [← map_intCast ι e]
    exact valuation_algebraMap_le_one irreducible_X _
  have hle : valuationAt irreducible_X (monomialDerivation (ι (C 1)) v / v) ≤ exp (1 : ℤ) := by
    have hsplit : monomialDerivation (ι (C 1)) v / v =
        (monomialDerivation (ι (C 1)) v / v -
          (e : F) * (monomialDerivation (ι (C 1)) RatFunc.X / RatFunc.X)) +
        (e : F) * (monomialDerivation (ι (C 1)) RatFunc.X / RatFunc.X) := by ring
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans (max_le (h1.trans ?_) ?_)
    · rw [← exp_zero]
      exact exp_le_exp.mpr (by norm_num)
    · rw [map_mul, h2]
      calc valuationAt irreducible_X (e : F) * exp (1 : ℤ) ≤ 1 * exp (1 : ℤ) := by gcongr
        _ = exp (1 : ℤ) := one_mul _
  have hlhs : valuationAt irreducible_X ((n : F) * (1 / RatFunc.X ^ 2)) = exp (2 : ℤ) := by
    rw [map_mul, show (n : F) = ι (C (n : ℚ)) by simp,
      (valuation_algebraMap_eq_one_iff irreducible_X _).mpr
        (by rw [X_dvd_iff, coeff_C_zero]; exact_mod_cast hn), one_mul, one_div,
      map_inv₀, map_pow, ← RatFunc.algebraMap_X, valuation_algebraMap_self, ← exp_nsmul,
      ← exp_neg]
    norm_num
  rw [h, Differential.logDeriv, hD] at hlhs
  rw [hlhs] at hle
  exact absurd (exp_le_exp.mp hle) (by norm_num)

end Risch.MonomialToolkit.Test
