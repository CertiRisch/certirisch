import Risch.G5.ShiftSmall
import Risch.G5.Base.PolySmall

/-!
# ADR 0038 P4, part 17: `b(x_A + t) ≡ 0 mod tᴷ` ⇒ `b ≡ b_K·(x − x_A)ᴷ mod p`

`Risch.G5.K.poly_smallσ`: for `b ∈ ℚ[x]` with `p`-integral coefficients, `deg b ≤ K`, `x_A` `p`-integral, if the
first `K` coefficients of `b(x_A + t)` lie in `p·ℤ_p` then every coefficient of
`b − b_K·(x − x_A)ᴷ` does (over `ℤ_p`: `b(x_A + t) − b_K tᴷ` has all coefficients in `p`, and so does
its composition with `t = x − x_A`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

end Risch.G5
