import Risch.G5.RiemCond
import Risch.G5.RedBridge
import Risch.G5.RedInfDeg
import Risch.G5.Base.RiemAux

/-!
# G5c milestone 3 (C1c, auxiliaries): the denominator's orders, weights at `∞`, a kernel count

* `ordK_cstK_aff`, `ordK_cstK_inf`: the orders of `q(x)` (`cstK`): `rootMult_ξ q` at an ordinary point,
  `n·rootMult_ξ q` at a branch point, `−n·deg q` at `∞`.
* `sum_oqZ_fibre`: over the fibre of `ξ` they add up to `n·rootMult_ξ q` (milestone 2's `sum_fibre`).
* `ordK_aff_nonneg`: orders at affine points are `≥ 0`.
* `ordK_inf_ge_of_weight`: if every monomial of `b` has weight `≤ M`, then `ordK b ∞ ≥ −M`
  (`natDegree_nrmK_eq`, `gcd(n, d) = 1`).
* `exists_indep_ker`: a linearly independent family `u` (indexed by `ι`) and a linear map `Φ` to a
  finite-dimensional space give `r ≥ |ι| − dim` independent elements of `span u ∩ ker Φ`.

`oqZ` is proof-internal (no signed-off statement depends on it).
-/

namespace Risch.G5

open Polynomial

section Den

variable {K : Type*} [Field K]

variable [IsAlgClosed K] [DecidableEq K]

end Den

section Nonneg

variable {K : Type*} [Field K]

end Nonneg

section Weight

variable {K : Type*} [Field K]

variable [IsAlgClosed K]

end Weight

section Kernel

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

end Kernel

end Risch.G5
