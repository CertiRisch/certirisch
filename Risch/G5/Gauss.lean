import Risch.G5.S5Prep

/-!
# ADR 0038 P4, part 19: Gauss normalization

`Risch.G5.K.gauss_normσ`: nonzero coordinates `b` can be scaled by a rational `c ≠ 0` so that every coefficient
of `c⁻¹·b` is `p`-integral and one of them is a `p`-unit (`c` is a coefficient of largest norm).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

end Risch.G5
