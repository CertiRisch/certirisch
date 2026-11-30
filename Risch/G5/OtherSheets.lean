import Risch.G5.Sister

/-!
# ADR 0038 P4, part 8: the sheets `r ≠ 0`

On the branch `u·Y₀` (`uⁿ = 1`, `u ≠ 1`) the point over `x_A` is `(x_A, u·y_A)`, which lies on a place
`v ≠ v_A` of `A`'s fibre (`exists_place_of_point` (deleted in debt 21 S7)). If `ord_v z ≥ k` at every place over `x_A` other
than `A`, then `z`'s expansion on `u·Y₀` vanishes to order `k` (`sheet_vanish` (deleted in debt 21 S7), by P3b).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

end Risch.G5
