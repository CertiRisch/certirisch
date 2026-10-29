import Risch.Rational.Derivation

/-!
# Sanity tests for the scoped `Differential ℚ` instances

With `open scoped Risch` and no instance arguments: constants of `ℚ` have
derivative `0`, `X′ = 1` in `ℚ(x)`, and `X` is not a constant (so the
derivation on `ℚ(x)` is not the zero one). `rat_deriv_eq_zero` holds for an
arbitrary `Differential ℚ`, not only the scoped one.
-/

namespace Risch.RatInstances.Test

open scoped Differential Risch

example : (1 / 2 : ℚ)′ = 0 := rat_deriv_eq_zero _

example (d : Differential ℚ) : (3 / 7 : ℚ)′ = 0 := rat_deriv_eq_zero _

example : (RatFunc.X : RatFunc ℚ)′ = 1 := deriv_X

example : (RatFunc.C (5 : ℚ))′ = 0 := deriv_C _

/-- Negative control: `X` is not a constant of `ℚ(x)`. -/
example : (RatFunc.X : RatFunc ℚ)′ ≠ 0 := by
  rw [deriv_X]; exact one_ne_zero

/-- `(X²)′ = 2X`. -/
example : (RatFunc.X ^ 2 : RatFunc ℚ)′ = 2 * RatFunc.X := by
  rw [pow_two, Derivation.leibniz, deriv_X, smul_eq_mul]; ring

end Risch.RatInstances.Test
