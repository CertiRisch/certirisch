import Risch.G5.SheetZero

/-!
# ADR 0038 P4, part 13b: `W^N ∣ ψ₀` on sheet `0`

`sheet0_vanish` (deleted in debt 21 S7): if `ord_v z ≥ N·E(v)` at every finite place and every place of `E` lies in `A`'s
disc, the sheet-`0` expansion of `z` (integral coordinates) is divisible over `ℤ_p` by the
distinguished `W = ∏_{E(w) ≠ 0} π_w(x_A + s)^{N·E(w)}` of degree `N·deg E` (P3c at each place;
the factors are pairwise coprime: distinct fibres have distinct `π`, and a fibre has one disc place,
`disc_place_unique` (deleted in debt 21 S7)). So its first `N·deg E` coefficients lie in `p·ℤ_p`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

end Risch.G5
