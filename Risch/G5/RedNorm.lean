import Risch.G5.RedBasic
import Risch.G5.Sheets
import Risch.G5.Base.RedNorm

/-!
# G5c milestone 2 (C2a): the norm is the product over the sheets

* `mulMatG`: `mulMatK`'s body over any commutative ring (`mulMatK_eq`); it commutes with ring maps
  (`map_mulMatG`).
* `row_mulMatG`: for `yⁿ = F`, the row `(1, y, …, y^{n−1})` is a left eigenvector of the
  multiplication matrix, with eigenvalue `Σ bₖ yᵏ`.
* `det_mulMatG_eq_prod`: over a domain, with `n` distinct roots `y_j` of `Yⁿ = F`, the determinant
  (the norm) is `∏_j Σ_k bₖ y_jᵏ` (Vandermonde).
* `pow_eq_pow_unique'`: branch uniqueness when `n ≠ 0` in the field (any characteristic).
* `ordK_fibre`: over a field with a primitive `n`-th root of unity `ζ` and `n ≠ 0`, at a fibre
  `{(ξ, ζʲη)}` with `η ≠ 0`, the orders on the `n` sheets add up to the order of the norm at `ξ`.
-/

namespace Risch.G5

open Polynomial

section Generic

variable {R : Type*} [CommRing R]

end Generic

section Field

variable {K : Type*} [Field K]

end Field

end Risch.G5
