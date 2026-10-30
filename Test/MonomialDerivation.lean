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

/-- `κ_D` kills `t` but not the coefficient `x`. -/
example : coeffDerivation t = 0 := monomialDerivation_X 0

example : coeffDerivation x = 1 := deriv_x 0

/-- Negative control: `κ_D` is not `d/dt` (`κ_D t = 0`, `t′ = 1` under `d/dt`). -/
example : coeffDerivation t ≠ ratDerivation t := by
  rw [show coeffDerivation t = 0 from monomialDerivation_X 0]
  change (0 : RatFunc (RatFunc ℚ)) ≠ ratDeriv RatFunc.X
  rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]
  simp

/-- The decomposition `Δ = κ_D + w·d/dt` on `x·t`. -/
example (w : RatFunc (RatFunc ℚ)) :
    monomialDerivation w (x * t) = coeffDerivation (x * t) + w * ratDerivation (x * t) :=
  monomialDerivation_eq_coeffDerivation_add w _

/-- Uniqueness needs the derivation to extend `K`'s: `ratDerivation` on `K(t)`,
`K = ℚ(x)`, sends `t` to `1` but kills `x`, and it is not
`monomialDerivation 1`. -/
example : ratDerivation ≠ monomialDerivation (1 : RatFunc (RatFunc ℚ)) := by
  intro h
  have h1 := congrArg (fun D => D x) h
  simp only [deriv_x] at h1
  change ratDeriv (algebraMap (RatFunc ℚ) _ RatFunc.X) = 1 at h1
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap] at h1
  simp at h1

/-- Consistency: over `ℚ` (zero derivation), `monomialDerivation 1` is `d/dt`. -/
example : monomialDerivation (1 : RatFunc ℚ) = ratDerivation := monomialDerivation_one

/-- Negative control: over `ℚ`, `w = 0` gives the zero derivation ... -/
example : monomialDerivation (0 : RatFunc ℚ) = 0 :=
  (monomialDerivation_unique 0 0 (fun c => by simp [rat_deriv_eq_zero c]) rfl).symm

/-- ... while `w = 1` does not. -/
example : monomialDerivation (1 : RatFunc ℚ) ≠ 0 := by
  intro h
  have := congrArg (fun D => D RatFunc.X) h
  simp at this

end Risch.MonomialDerivation.Test
