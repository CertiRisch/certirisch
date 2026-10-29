import Risch
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Smoke tests for the differential-field API

Sanity tests against the real derivation `d/dX` on `ℚ(X)`
(`Risch/Rational/Derivation.lean`), not the zero derivation: each of them
would fail if the instance were trivial.  They are not the integration
corpus, which does not exist yet.
-/

namespace Risch

open scoped Differential
open Polynomial

/-- `ℚ` with the zero derivation (its only derivation), so that the scoped
instance `Risch.instDifferentialRatFunc` applies to `ℚ(X)`. -/
local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

/-- `X′ = 1`. -/
theorem smoke_deriv_X : (RatFunc.X : RatFunc ℚ)′ = 1 := by
  change ratDeriv RatFunc.X = 1
  rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]
  simp

/-- `c′ = 0` for every `c : ℚ`. -/
theorem smoke_deriv_C (c : ℚ) : (RatFunc.C c : RatFunc ℚ)′ = 0 := by
  change ratDeriv (RatFunc.C c) = 0
  rw [← RatFunc.algebraMap_C, ratDeriv_algebraMap]
  simp

/-- `X` is not a constant, so the derivation is not zero. -/
example : (RatFunc.X : RatFunc ℚ) ∉ Constants (RatFunc ℚ) := by
  rw [mem_constants_iff, smoke_deriv_X]
  exact one_ne_zero

/-- Rational constants are constants. -/
example (c : ℚ) : (RatFunc.C c : RatFunc ℚ) ∈ Constants (RatFunc ℚ) :=
  smoke_deriv_C c

example (n : ℕ) : (n : RatFunc ℚ) ∈ Constants (RatFunc ℚ) := by
  rw [mem_constants_iff]
  simp

/-- Leibniz rule on a concrete element: `(X²)′ = 2X`.

This goes through `ratDeriv_mul` rather than `Derivation.leibniz`: the generic
Mathlib lemmas do not currently apply to this instance, because `ratDerivation`
uses `Ring.toIntAlgebra` while instance search on `RatFunc ℚ` finds
`RatFunc.instAlgebraOfPolynomial ℚ ℤ`. -/
example : ((RatFunc.X : RatFunc ℚ) ^ 2)′ = 2 * RatFunc.X := by
  change ratDeriv (RatFunc.X ^ 2) = 2 * RatFunc.X
  rw [pow_two, ratDeriv_mul]
  change (RatFunc.X : RatFunc ℚ)′ * _ + _ * (RatFunc.X : RatFunc ℚ)′ = _
  rw [smoke_deriv_X]
  ring

end Risch
