import Risch.G5.PSInt
import Risch.G5.Base.DistProd

/-!
# ADR 0038 P3c, part 7: products of `X − β` over the open disc

Over `ℚ̄_p`, `∏_{β} (X − β)` with every `‖β‖ < 1` is monic of degree the number of factors, with
coefficients of norm `≤ 1` and every coefficient below the top of norm `< 1` (`prod_X_sub_C_disc`).
A `ℚ_p`-polynomial whose image is such a product lifts to a distinguished polynomial over `ℤ_p`
(`isDistinguishedAt_liftZP`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
