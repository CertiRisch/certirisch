import Risch.Rational.Transport

/-!
# Tests for the transport `ℚ(x) → C(x)`

Concrete integrator runs are not evaluated in the kernel (that would compute
gcds there, ADR 0003 §6); the corollary is instantiated at
`AlgebraicClosure ℚ`, and `ratFuncMap` is checked on `x` and on `(x²)′ = 2x`.
-/

namespace Risch.TransportTest

open Polynomial
open scoped Differential Risch

abbrev Qbar := AlgebraicClosure ℚ

noncomputable local instance : Differential Qbar := ⟨0⟩

local instance : Fact (∀ c : Qbar, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

/-- The corollary applies at `AlgebraicClosure ℚ`. -/
example {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) :=
  integrateRational_integral_algebraicClosure h

/-- `x ↦ x`. -/
theorem ratFuncMap_X : ratFuncMap (algebraMap ℚ Qbar) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

/-- `(x²)′ = 2x` survives the transport (constants written with `RatFunc.C`,
ADR 0003 §4). -/
theorem deriv_X_sq_map :
    (ratFuncMap (algebraMap ℚ Qbar) (RatFunc.X ^ 2))′ = RatFunc.C 2 * RatFunc.X := by
  rw [map_pow, ratFuncMap_X]
  change ratDeriv (RatFunc.X ^ 2) = _
  rw [← RatFunc.algebraMap_X, ← map_pow, ratDeriv_algebraMap, Polynomial.derivative_X_pow]
  simp [RatFunc.algebraMap_X]

end Risch.TransportTest
