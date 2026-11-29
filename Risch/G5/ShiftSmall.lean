import Risch.G5.SheetSep
import Risch.G5.Base.ShiftSmall

/-!
# ADR 0038 P4, part 16: all sheets small ⇒ every coordinate small

`Risch.G5.K.shift_smallσ`: if on every sheet `ζʳ·Y₀` (`r < n`) the expansion `Σ_j b_j(x_A + t)(ζʳY₀)ʲ` has its
first `K` coefficients in `p·ℤ_p`, then so does every `b_j(x_A + t)` (`sheets_sep` over `ℤ_p`, then
divide by the unit `Y₀ʲ`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

end Risch.G5
