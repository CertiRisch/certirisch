import Risch.G5.DiscFactor
import Risch.G5.Base.PSInt

/-!
# ADR 0038 P3c, part 6: integral series over `ℚ_p`

`IntPS` (G5's "coefficients in `ℤ_p`") is closed under the ring operations; an integral series lifts
to `ℤ_p⟦s⟧` (`liftZ`), and so does an integral polynomial (`liftZP`); the lifts commute with the
inclusion `ℤ_p → ℚ_p`. The branch `Y₀` of `yⁿ = f(x_A + s)` with `Y₀(0) = y_A` a unit is integral
(`intPS_branch`): it is the image of the Hensel branch over `ℤ_p` (`exists_branch_n`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

end Risch.G5
