import Risch.Rational.RatFn

/-!
# Sanity tests for `Risch.RatFn` (draft, awaiting definition sign-off)

Executable data is compared with `decide +kernel` (ADR 0003 §6); no
`RatFunc` instances are involved, so the `ℚ` diamond does not arise
(ADR 0003 §4). The `toRatFunc` correspondence lemmas come after sign-off.
-/

namespace Risch.RatFn.Test

open CompPoly CPolynomial

/-- `x` as an executable rational function. -/
def x : RatFn ℚ := ofPoly X
/-- `1/x`. -/
def invX : RatFn ℚ := ⟨1, X, by decide +kernel⟩
/-- `(x² − 1)/(x − 1)`, not reduced. -/
def q : RatFn ℚ := ⟨X ^ 2 - 1, X - 1, by decide +kernel⟩

-- `x′ = 1`
theorem deriv_x : (deriv x).Equiv 1 := by decide +kernel
-- `c′ = 0` for a constant
theorem deriv_const : (deriv (ofPoly (C (3/7 : ℚ)))).Equiv 0 := by decide +kernel
-- `x` is not a constant: its derivative is not equivalent to `0`
theorem deriv_x_ne : ¬ (deriv x).Equiv 0 := by decide +kernel
-- a non-polynomial: `(1/x)′ = −1/x²`
theorem deriv_invX : (deriv invX).Equiv ⟨-1, X ^ 2, by decide +kernel⟩ := by
  decide +kernel
-- Leibniz rule on an instance: `(x · 1/x)′ ≡ 0`
theorem deriv_mul_inv : (deriv (x * invX)).Equiv 0 := by decide +kernel
-- normalization: `(x² − 1)/(x − 1)` becomes `(x + 1)/1`, which is reduced
theorem normalize_q : normalize q = ⟨X + 1, 1, one_ne_zero⟩ := by decide +kernel
theorem normalize_q_reduced : (normalize q).IsReduced := by decide +kernel
theorem q_not_reduced : ¬ q.IsReduced := by decide +kernel
-- normalization makes the denominator monic: `2/(2x)` becomes `1/x`
theorem normalize_monic :
    normalize ⟨C 2, C 2 * X, by decide +kernel⟩ = invX := by decide +kernel
-- `x⁻¹` is `1/x`; `0⁻¹ = 0`
theorem inv_x : x⁻¹ = invX := by decide +kernel
theorem inv_zero' : (0 : RatFn ℚ)⁻¹ = 0 := by decide +kernel

end Risch.RatFn.Test
