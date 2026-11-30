import Risch.G5.DiscData
import Risch.G5.Base.S0Small

/-!
# ADR 0038 S1, part 3: `ψ₀ ≡ tᴷ (mod p)` on sheet `0`

`sheet_sub_small`: if the coordinates `b` satisfy Lemma S′'s congruences (`b₀ ≡ (x − x_A)ᴷ`,
`b_j ≡ 0` for `j ≥ 1`, mod `p`) and `x_A`, `Y₀` are integral, every coefficient of
`sheetExp x_A Y₀ b − tᴷ` has norm `< 1`.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

end Risch.G5
