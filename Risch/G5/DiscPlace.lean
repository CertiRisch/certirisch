import Risch.G5.PsiVal

/-!
# ADR 0038 P4, part 11: a place in `A`'s disc, over `ℚ̄_p`

For a listed place `w` of a checked support passing `inDisc` (under good reduction, `y_A` a unit):
`deg μ = deg π` and `π(x_A + s)` is a disc polynomial over `ℚ̄_p` (all roots in the open disc), so it
lifts to a distinguished polynomial over `ℤ_p` (`disc_place_facts` (deleted in debt 21 S7); from P3c's proof).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
