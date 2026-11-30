import Risch.G5.S1Prep
import Risch.G5.Base.DiscData

/-!
# ADR 0038 S1, part 2: the disc data on sheet `0`

`unit_split`: if a distinguished `W^N` divides `S ∈ ℤ_p⟦t⟧` and `S ≡ t^{N·deg W} (mod p)`, then
`S = W^N·h` with `h` a unit and `S − t^{N deg W} = p·G₁`. `disc5` packages a differential `ω` with
these as ADR 0023's `Disc` (zeros `W^N`, poles `t^{N deg W}`, `u = h`, `B = G₁`); `disc5_hyp` is its
`Hyp`.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])
local notation "𝔪" => IsLocalRing.maximalIdeal ℤ_[p]

end Risch.G5
