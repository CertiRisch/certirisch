import Risch.Rational.IntegrateSound

/-!
# `integrateRational_sound` at `ℚ`

The theorem applies with no instance arguments: the derivations are the
scoped `0` on `ℚ` (`Risch.instDifferentialRat`) and `d/dx` on `ℚ(x)`
(`Risch.instDifferentialRatFunc`).
-/

namespace Risch.IntegrateSoundTest

open scoped Differential Risch

example (f : RatFn ℚ) := integrateRational_sound f

end Risch.IntegrateSoundTest
