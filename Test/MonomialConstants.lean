import Risch.Monomial.Constants
import Risch.Rational.LogDeriv
import Risch.Rational.Hermite

/-!
# Sanity tests for H2a and H2b (ADR 0004, T6)

Positive S4 controls (moved from T4): `log x` and `exp(−x²)` over `ℚ(x)` are
regular, hence elementary monomials. Negative controls: in the non-regular
examples of `Test/Monomial.lean` (over `L₁ = ℚ(x)(log x)`), the hypotheses
of H2a and H2b do fail.
-/

namespace Risch.MonomialConstants.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

noncomputable def η₁ : F[X] := Polynomial.C (RatFunc.X⁻¹)
abbrev L₁ := MonomialExt F η₁

noncomputable def ηG : F[X] := Polynomial.C (-2 * RatFunc.X) * X
abbrev G := MonomialExt F ηG

lemma logDeriv_X : Differential.logDeriv (RatFunc.X : F) = RatFunc.X⁻¹ := by
  rw [Differential.logDeriv, deriv_X, one_div]

lemma t₁_deriv : (MonomialExt.t : L₁)′ = algebraMap F L₁ (Differential.logDeriv RatFunc.X) := by
  rw [logDeriv_X]
  exact MonomialExt.deriv_t_of_eq_C (η := η₁) rfl

/-- `log x` is regular over `ℚ(x)` (H2a; `1/x` is not a derivative in `ℚ(x)`). -/
theorem log_isRegular : IsRegular F (MonomialExt.t : L₁) :=
  ⟨MonomialExt.transcendental_t _,
    noNewConstants_of_logarithm _ RatFunc.X t₁_deriv (MonomialExt.transcendental_t _)
      (fun v hv => not_exists_deriv_eq_inv_X ⟨v, hv.trans logDeriv_X⟩)⟩

example : IsElementaryMonomial F (MonomialExt.t : L₁) :=
  ⟨log_isRegular, Or.inl ⟨RatFunc.X, RatFunc.X_ne_zero, t₁_deriv⟩⟩

lemma deriv_neg_X_sq : (-RatFunc.X ^ 2 : F)′ = -2 * RatFunc.X := by
  rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The Gaussian is regular over `ℚ(x)` (H2b; `−2x` is not the logarithmic
derivative of a radical). -/
theorem gaussian_isRegular : IsRegular F (MonomialExt.t : G) := by
  refine ⟨MonomialExt.transcendental_t _, noNewConstants_of_exponential _ (-RatFunc.X ^ 2)
    ?_ (MonomialExt.transcendental_t _) ?_⟩
  · rw [deriv_neg_X_sq]
    exact MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl
  · rw [deriv_neg_X_sq, show (-2 * RatFunc.X : F) =
        algebraMap ℚ[X] F (Polynomial.C (-2) * X) by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; simp]
    exact not_isLogDerivRadical_algebraMap_polynomial (mul_ne_zero (by simp) X_ne_zero)

example : IsElementaryMonomial F (MonomialExt.t : G) := by
  refine ⟨gaussian_isRegular, Or.inr ⟨(MonomialExt.transcendental_t _).ne_zero, -RatFunc.X ^ 2, ?_⟩⟩
  rw [Differential.logDeriv, deriv_neg_X_sq, MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl,
    mul_div_assoc, div_self (MonomialExt.transcendental_t _).ne_zero, mul_one]

/-- Negative control for H2a: over `L₁`, `1/x` is a derivative (of `t₁`), so
H2a does not apply to a second `log x` (which indeed adds a constant). -/
example : ∃ v : L₁, v′ = algebraMap F L₁ RatFunc.X⁻¹ :=
  ⟨MonomialExt.t, MonomialExt.deriv_t_of_eq_C (η := η₁) rfl⟩

/-- Negative control for H2b: over `L₁`, `(t₁/2)′ = 1/(2x)` is the logarithmic
derivative of a radical (`n = 2`, `v = x`), so H2b does not apply to `√x`. -/
example : IsLogDerivRadical (algebraMap F L₁ (2 * RatFunc.X)⁻¹) := by
  refine ⟨2, algebraMap F L₁ RatFunc.X, two_ne_zero,
    (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero, ?_⟩
  rw [Differential.logDeriv, deriv_algebraMap, ← map_div₀, ← Differential.logDeriv, logDeriv_X,
    show ((2 : ℤ) : L₁) = algebraMap F L₁ 2 by rw [map_ofNat]; norm_num, ← map_mul]
  congr 1
  rw [mul_inv]
  field_simp

end Risch.MonomialConstants.Test
