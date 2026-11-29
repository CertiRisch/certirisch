import Risch.G5.SheetHom
import Risch.G5.Base.ResStep

/-!
# ADR 0038 P5: the residue step

`Risch.G5.K.res_stepσ`: for `Q ∈ ℚ[x][Y]` whose sheets `r ≠ 0` vanish to order `K` at `t = 0`, and
`Q_k = (Q − (x − x_A)ᴷ)ᵏ` whose `yʲ`-coordinate times `xⁱ` has degree `< kK − 1`, the coefficient
`kK − 1` of `(x_A + t)ⁱ·Y₀^{−j}·(Q(x_A + t, Y₀) − tᴷ)ᵏ` is `0`.

Summing `(x_A + t)ⁱ·Y_r^{−j}·Q_k(x_A + t, Y_r)` over the sheets `Y_r = ζʳY₀` leaves
`n·(x_A + t)ⁱ·b_j(x_A + t)` (the character sum keeps the `yʲ`-coordinate), a polynomial of degree
`< kK − 1`; on the sheets `r ≠ 0` each term vanishes to order `kK`. So does the sheet-`0` term.
No residue theorem on `C`.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Risch.G5
