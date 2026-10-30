import Risch.DifferentialAlgebra.MonomialDerivation

/-!
# Sanity tests for `monomialDerivation` (ADR 0004, S1)

Over `K = ℚ(x)` with `x′ = 1`, so the coefficient part `κ_D` is not zero:
`Δ` must differentiate the coefficient `x` as well as `t`.
-/

namespace Risch.MonomialDerivation.Test

open Polynomial
open scoped Differential Risch

/-- `x` as an element of `K(t)`, `K = ℚ(x)`. -/
noncomputable abbrev x : RatFunc (RatFunc ℚ) := algebraMap (RatFunc ℚ) _ RatFunc.X

/-- `t` itself. -/
noncomputable abbrev t : RatFunc (RatFunc ℚ) := RatFunc.X

example (w : RatFunc (RatFunc ℚ)) : monomialDerivation w t = w := monomialDerivation_X w

/-- `x′ = 1` in `K(t)`: `Δ` extends `d/dx` on `K`. -/
lemma deriv_x (w : RatFunc (RatFunc ℚ)) : monomialDerivation w x = 1 := by
  rw [monomialDerivation_algebraMap, deriv_X, map_one]

/-- `(x·t)′ = t + x·w`: both parts of `Δ` are exercised. -/
example (w : RatFunc (RatFunc ℚ)) : monomialDerivation w (x * t) = t + x * w := by
  rw [Derivation.leibniz, monomialDerivation_X, deriv_x, smul_eq_mul, smul_eq_mul]
  ring

/-- Quotient rule with a non-constant coefficient:
`(1/(x + t))′ = −(1 + w)/(x + t)²`. -/
example (w : RatFunc (RatFunc ℚ)) :
    monomialDerivation w (x + t)⁻¹ = -(1 + w) / (x + t) ^ 2 := by
  rw [Derivation.leibniz_inv, map_add, deriv_x, monomialDerivation_X, smul_eq_mul,
    div_eq_mul_inv, inv_pow]
  ring

/-- Negative control: `Δ` is not `d/dt` alone; `x′ = 1 ≠ 0` even for `w = 0`. -/
example : monomialDerivation (0 : RatFunc (RatFunc ℚ)) x ≠ 0 := by
  rw [deriv_x]
  exact one_ne_zero

end Risch.MonomialDerivation.Test
