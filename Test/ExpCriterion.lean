import Risch.Monomial.ExpCriterion
import Risch.Rational.LogDeriv

/-!
# Sanity tests for H5 (ADR 0004, T11)

`E = ℚ(x)(t)`, `t = eˣ` (`g = x`, `t′ = t`): `∫ eˣ` is elementary (`a = 1`), in
both directions of H5. The negative instance of H5 is the Gaussian (T12).
-/

namespace Risch.ExpCriterion.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

noncomputable def ηE : F[X] := Polynomial.C RatFunc.X′ * X
abbrev Ex := MonomialExt F ηE

lemma ht : (MonomialExt.t : Ex)′ = algebraMap F Ex RatFunc.X′ * MonomialExt.t :=
  MonomialExt.deriv_t_of_eq_C_mul_X (η := ηE) rfl

lemma hreg : IsRegular F (MonomialExt.t : Ex) := by
  have htr := MonomialExt.transcendental_t (K := F) ηE
  refine ⟨htr, (noNewConstants_iff_model _ htr (η := ηE) (MonomialExt.deriv_t _)).mpr
    (modelNoNewConstants_of_hyperexp _ ?_)⟩
  rw [deriv_X, show (1 : F) = algebraMap ℚ[X] F (Polynomial.C 1) by simp]
  exact not_isLogDerivRadical_algebraMap_polynomial (by simp)

/-- `∫ eˣ = eˣ`, through H5 (`1 = 1′ + 1·x′`). -/
example : HasElementaryIntegral Ex (algebraMap F Ex 1 * MonomialExt.t) :=
  (hasElementaryIntegral_mul_exp_iff _ RatFunc.X 1 ht hreg (MonomialExt.adjoin_t _)).mpr
    ⟨1, by rw [Derivation.map_one_eq_zero, deriv_X, zero_add, one_mul]⟩

/-- ... and back: an antiderivative gives a solution of `f = a′ + a·x′`. -/
example : ∃ a : F, (1 : F) = a′ + a * RatFunc.X′ :=
  (hasElementaryIntegral_mul_exp_iff _ RatFunc.X 1 ht hreg (MonomialExt.adjoin_t _)).mp
    (hasElementaryIntegral_of_eq_deriv (v := MonomialExt.t) (by rw [ht, deriv_X, map_one]))

end Risch.ExpCriterion.Test
