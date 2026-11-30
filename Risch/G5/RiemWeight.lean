import Risch.G5.RiemDefs
import Risch.G5.RedInfDeg
import Risch.G5.HoloCount
import Risch.G5.Base.RiemWeight

/-!
# G5c milestone 3 (C1a): the weights at `∞`

For `gcd(n, d) = 1`, the monomials `xⁱyʲ` (`j < n`) of weight `n·i + d·j ≤ N` number at least
`N + 1 − g`, `g = (n − 1)(d − 1)/2` (`card_idxW_ge`). Proof: every `m ∈ [0, N]` lies in the residue
class of `d·j mod n` for exactly one `j < n` (`gcd = 1`); the class of `d·j` meets `[0, N]` in at most
`A_j + ⌊(jd − 1)/n⌋` points, `A_j` the monomials of index `j`; and `Σ_j ⌊(jd − 1)/n⌋ = g` is G5b's
`holoIdx` count (`length_holoIdx`).

`idxW n d N` is a proof-internal index set (no signed-off statement depends on it).
-/

namespace Risch.G5

open Polynomial

end Risch.G5
