import Risch.Examples.Gaussian

/-!
# T12 exit controls (ADR 0004): the Gaussian

* (i) positive control in the same field: over `ℚ`, the Gaussian model's own
  derivative `t′ = −2x·t` has an elementary integral (`t`), so H6′ does not
  hold because `HasElementaryIntegral` is false everywhere in `E`;
* H6′ at `C = ℚ` and the closed same-constants corollary at
  `AlgebraicClosure ℚ` (T12 (iv)) are stated in `Risch/Examples/Gaussian.lean`;
  here they are applied.
-/

namespace Risch.Gaussian.Test

open Polynomial
open scoped Differential Risch

abbrev G := MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X)

/-- **(i)** `∫ −2x·e^{−x²} = e^{−x²}` in the Gaussian field. -/
example : HasElementaryIntegral G
    (algebraMap (RatFunc ℚ) G (-2 * RatFunc.X) * MonomialExt.t) :=
  hasElementaryIntegral_of_eq_deriv (v := MonomialExt.t) (MonomialExt.deriv_t_of_eq_C_mul_X rfl)

/-- ... while `∫ e^{−x²}` is not (H6′ at `ℚ`). -/
example : ¬ HasElementaryIntegral G MonomialExt.t := gaussian_not_elementary_model ℚ

/-- **(iv)** the closed corollary over `AlgebraicClosure ℚ`. -/
example : letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ¬ HasElementaryIntegral
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
      MonomialExt.t :=
  gaussian_not_elementary_algebraicClosure_sameConstants

/-- The unsolvable equation, and a negative control: the equation with
right-hand side `−2x` instead of `1` is solvable (`a = 1`), so the
argument is not vacuous. -/
example : ¬ ∃ a : RatFunc ℚ, (1 : RatFunc ℚ) = a′ + a * (-2 * RatFunc.X) :=
  not_exists_deriv_add_mul_neg_two_X_eq_one

example : ∃ a : RatFunc ℚ, (-2 * RatFunc.X : RatFunc ℚ) = a′ + a * (-2 * RatFunc.X) :=
  ⟨1, by rw [Derivation.map_one_eq_zero, zero_add, one_mul]⟩

end Risch.Gaussian.Test
