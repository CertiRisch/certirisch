import Risch.G5.S0Small

/-!
# ADR 0038 S1, part 4: the degree bound for the residue step

`qk_deg`: if `z = Q(x, y)` has `v_∞(z) ≤ v_∞(x)ᴷ`, then for `Q_k = (Q − (x − x_A)ᴷ)ᵏ` and a row
`(i, j)` of the holomorphic basis (`n·i + n + 1 ≤ j·deg f`), `xⁱ` times `Q_k`'s `yʲ`-coordinate is
`0` or of degree `< kK − 1` (`inf_wdeg` with `M = kK`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Risch.G5
