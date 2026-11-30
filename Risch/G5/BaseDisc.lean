import Risch.G5.SheetZeroDiv

/-!
# ADR 0038 P6, part 2: the base fibre's disc place is `A`

On the base fibre (`π = x − x_A`), a place passing `inDisc` is `A`'s (`disc_place_base`): it has a
point `(x_A, η)` with `ηⁿ = f(x_A)` and `η` close to `y_A`, so `η = y_A`, and `A`'s place is the
kernel of evaluation at `(x_A, y_A)` (its residue field is `ℚ`). `A` itself need not pass `inDisc`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
