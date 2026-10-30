import Risch.Monomial.Liouville
import Risch.Rational.LogDeriv
import Risch.Rational.Hermite

/-!
# Sanity tests for H3 (ADR 0004, T7–T8)

H3 applies to `log x` and to `exp(−x²)` over `ℚ(x)` (non-vacuity). Negative
control: over `ℚ`, `t′ = 1` is a regular monomial but neither a logarithm
nor an exponential, and `ℚ(t)` is **not** a Liouville extension of `ℚ`
(`1 = t′` there, but `1` has no Liouville form over `ℚ`). So H3's
"elementary" hypothesis cannot be dropped.
-/

namespace Risch.MonomialLiouville.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

noncomputable def η₁ : F[X] := Polynomial.C (Differential.logDeriv RatFunc.X)
abbrev L₁ := MonomialExt F η₁

noncomputable def ηG : F[X] := Polynomial.C (-RatFunc.X ^ 2 : F)′ * X
abbrev G := MonomialExt F ηG

lemma logDeriv_X : Differential.logDeriv (RatFunc.X : F) = RatFunc.X⁻¹ := by
  rw [Differential.logDeriv, deriv_X, one_div]

/-- H3 for `log x` over `ℚ(x)`. -/
example : IsLiouville F L₁ := by
  have ht : (MonomialExt.t : L₁)′ = algebraMap F L₁ (Differential.logDeriv RatFunc.X) :=
    MonomialExt.deriv_t_of_eq_C (η := η₁) rfl
  refine isLiouville_of_isElementaryMonomial (MonomialExt.t : L₁) ⟨⟨MonomialExt.transcendental_t _,
    noNewConstants_of_logarithm _ RatFunc.X ht (MonomialExt.transcendental_t _)
      (fun v hv => not_exists_deriv_eq_inv_X ⟨v, hv.trans logDeriv_X⟩)⟩,
    Or.inl ⟨RatFunc.X, RatFunc.X_ne_zero, ht⟩⟩ (MonomialExt.adjoin_t _)

lemma deriv_neg_X_sq : (-RatFunc.X ^ 2 : F)′ = -2 * RatFunc.X := by
  rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- H3 for the Gaussian field over `ℚ(x)`. -/
example : IsLiouville F G := by
  have htr := MonomialExt.transcendental_t (K := F) ηG
  have ht : (MonomialExt.t : G)′ = algebraMap F G (-RatFunc.X ^ 2 : F)′ * MonomialExt.t :=
    MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl
  refine isLiouville_of_isElementaryMonomial (MonomialExt.t : G) ⟨⟨htr,
    noNewConstants_of_exponential _ _ ht htr ?_⟩, Or.inr ⟨htr.ne_zero, -RatFunc.X ^ 2, ?_⟩⟩
    (MonomialExt.adjoin_t _)
  · rw [deriv_neg_X_sq, show (-2 * RatFunc.X : F) =
        algebraMap ℚ[X] F (Polynomial.C (-2) * X) by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; simp]
    exact not_isLogDerivRadical_algebraMap_polynomial (mul_ne_zero (by simp) X_ne_zero)
  · rw [Differential.logDeriv, ht, mul_div_assoc, div_self htr.ne_zero, mul_one]

/-! ### Negative control -/

noncomputable def η1 : ℚ[X] := Polynomial.C 1
abbrev Q1 := MonomialExt ℚ η1

lemma Q1_deriv_t : (MonomialExt.t : Q1)′ = 1 := by
  rw [MonomialExt.deriv_t_of_eq_C (η := η1) rfl, map_one]

/-- `t′ = 1` over `ℚ`: `ℚ(t)` is not Liouville over `ℚ`. -/
example : ¬ IsLiouville ℚ Q1 := by
  intro inst
  obtain ⟨ι₀, _, c₀, -, u₀, v₀, h⟩ := inst.isLiouville 1 Empty (fun e => e.elim)
    (fun e => e.elim) (fun e => e.elim) MonomialExt.t (by simp [Q1_deriv_t])
  simp [Differential.logDeriv, rat_deriv_eq_zero] at h

end Risch.MonomialLiouville.Test
