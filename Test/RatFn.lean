import Risch.Rational.RatFn

/-!
# Sanity tests for `Risch.RatFn`

Executable data is compared with `decide +kernel` (ADR 0003 §6); no
`RatFunc` instances are involved, so the `ℚ` diamond does not arise
(ADR 0003 §4). The link to `RatFunc` is tested over a generic `K` at the end.
Kernel times for every `decide +kernel` check are reported in the task notes.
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

-- Bézout certificate vs gcd (ADR 0003 §6): the certificate check only
-- multiplies and compares; `IsReduced` computes a gcd in the kernel.

/-- Reducedness with evidence: monic denominator and `u·num + v·den = 1`. -/
def IsReducedCert (f : RatFn ℚ) (u v : Poly ℚ) : Prop :=
  f.den.monic = true ∧ u * f.num + v * f.den = 1

instance (f : RatFn ℚ) (u v : Poly ℚ) : Decidable (IsReducedCert f u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem isReduced_of_cert {f : RatFn ℚ} {u v : Poly ℚ} (h : IsReducedCert f u v) :
    f.IsReduced :=
  ⟨h.1, Poly.gcdMonic_eq_one_of_bezout h.2⟩

/-- Small: `(x + 1)/(x² + 1)`, with `-(x − 1)/2 · (x + 1) + 1/2 · (x² + 1) = 1`. -/
def r : RatFn ℚ := ⟨X + 1, X ^ 2 + 1, by decide +kernel⟩
theorem r_reduced_gcd : r.IsReduced := by decide +kernel
theorem r_reduced_cert : r.IsReduced :=
  isReduced_of_cert (u := C (-1/2) * (X - 1)) (v := C (1/2)) (by decide +kernel)

/-- Larger: `(x⁵ + 3x² − 7)/(x⁶ + x + 1)`; Bézout coefficients with
denominators 237051, computed outside Lean. -/
def s : RatFn ℚ := ⟨ofArray #[(-7:ℚ)/1, (0:ℚ)/1, (3:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1], ofArray #[(1:ℚ)/1, (1:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (0:ℚ)/1, (1:ℚ)/1], by decide +kernel⟩
theorem s_reduced_gcd : s.IsReduced := by decide +kernel
theorem s_reduced_cert : s.IsReduced :=
  isReduced_of_cert (u := ofArray #[(-32813:ℚ)/237051, (4100:ℚ)/237051, (-11302:ℚ)/237051, (2015:ℚ)/237051, (-3820:ℚ)/237051, (-3346:ℚ)/237051]) (v := ofArray #[(7360:ℚ)/237051, (21340:ℚ)/237051, (-2015:ℚ)/237051, (3820:ℚ)/237051, (3346:ℚ)/237051]) (by decide +kernel)

end Risch.RatFn.Test

/-! ## The link to `RatFunc`, over a generic `K` -/

namespace Risch.RatFn.Test.Generic

open CompPoly CPolynomial
open scoped Differential Risch

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] [Fact (∀ c : K, c′ = 0)]

-- `RatFn.deriv` of `x` is `1` in `K(x)`, via the real derivation.
example : (deriv (ofPoly (X : Poly K))).toRatFunc = 1 := by
  rw [toRatFunc_deriv, toRatFunc_ofPoly, X_toPoly, RatFunc.algebraMap_X, deriv_X]

-- `RatFn.deriv` of a constant is `0`.
example (c : K) : (deriv (ofPoly (C c))).toRatFunc = 0 := by
  rw [toRatFunc_deriv, toRatFunc_ofPoly, C_toPoly, RatFunc.algebraMap_C, deriv_C]

-- A data check transfers: `Equiv` is semantic equality.
example (f g : RatFn K) (h : f.Equiv g) : f.toRatFunc = g.toRatFunc := (equiv_iff f g).mp h

end Risch.RatFn.Test.Generic
