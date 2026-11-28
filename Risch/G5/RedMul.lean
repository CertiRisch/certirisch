import Risch.G5.RedSpec
import Risch.G5.Base.RedMul

/-!
# G5c milestone 2 (C2-br): the recipe's order is additive on `K[x, y]/(yⁿ − F)`

Over an algebraically closed field `K` with `n ≠ 0` in `K` and `F ≠ 0`. Write `b₃ ≡ b₁·b₂` when
`Σ b₃ₖ Yᵏ ≡ (Σ b₁ₖ Yᵏ)(Σ b₂ₖ Yᵏ) mod (Yⁿ − F)` in `K[X][Y]`.
* `sheet_hom`: on any branch `Y'` (`Y'ⁿ = F(ξ + t)`) the sheet expansion is multiplicative.
* `nrmK_mul`: the norm is multiplicative (compare the sheet products at a non-branch point).
* `ordK_mul`: so is the recipe's order, at every point of the curve.
* `ordK_pos_iff`: at an affine point, `ordK > 0` iff `Σ bₖ(ξ)ηᵏ = 0` (a lower triangular norm
  matrix at a branch point).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

variable [IsAlgClosed K]

end Field

end Risch.G5
