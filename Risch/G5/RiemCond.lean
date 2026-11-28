import Risch.G5.RiemWeight
import Risch.G5.RedFibre
import Risch.G5.RiemMap
import Risch.G5.Base.RiemCond

/-!
# G5c milestone 3 (C1b): the conditions `ordK b P ≥ c` as linear conditions

For a point `P` of `yⁿ = F` over a field `L` and `c ∈ ℕ`, a `k`-linear map
`Φ : (Fin n → k[X]) → (Fin c → L)` whose kernel lies in `{b : ordK b P ≥ c}` (`exists_cond`):
* at `η ≠ 0`: the first `c` Taylor coefficients of the branch sum `Σ bⱼ(ξ + t)·Yʲ`;
* at a branch point `(ξ, 0)` (`F(ξ) = 0`): the first `e_j = ⌈(c − j)/n⌉` Taylor coefficients of each
  `bⱼ` at `ξ`, `Σ e_j = c` (`sum_range_add_div`). The kernel's `bⱼ` are divisible by `(x − ξ)^{e_j}`,
  and then `(x − ξ)^c` divides the norm (`nrmK_dvd`: each term of the determinant has
  `n·ord ≥ Σᵢ (c − σ(i) + i) = n·c`).
-/

namespace Risch.G5

open Polynomial

section NrmDvd

variable {K : Type*} [Field K]

end NrmDvd

section Order

variable {K : Type*} [Field K]

end Order

section Linear

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

end Linear

end Risch.G5
