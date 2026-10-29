import Risch.Rational.IntegrateSound

/-!
# `integrateRational_sound` at `ℚ`

The theorem applies with the trivial derivation on `ℚ` and the derivation
`d/dx` of `Risch.instDifferentialRatFunc` on `ℚ(x)`.
-/

namespace Risch.IntegrateSoundTest

open scoped Differential Risch

local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

example (f : RatFn ℚ) := integrateRational_sound f

end Risch.IntegrateSoundTest
