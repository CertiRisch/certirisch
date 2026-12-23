import Risch.AlgC.M4.P6.PlaceProdP
import Risch.Algebraic.Generic.GC.C2.SeriesInv

/-!
# ADR 0065 C2: the inverse of a truncated power series over `K[z]/(μ)`

`sinvT μ T a`: the first `T` coefficients of `a⁻¹` when `a(0)` is invertible mod `μ`
(`b₀ = a₀⁻¹`, `b_k = −b₀·Σ_{1 ≤ j ≤ k} a_j b_{k−j}`). **`approx_sinvT`**: it approximates `A⁻¹` when `a` approximates
`A` (used for `y`'s series through the θ-model, §12.8, transport item 3).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC CompPoly Polynomial

variable {K : Type} [Field K] [DecidableEq K]


section Approx

variable [CharZero K] {μ : Poly K} [Fact (Irreducible (CPolynomial.toPoly μ))] (hμ : (CPolynomial.toPoly μ).Monic)


end Approx

end Risch.GC.C2
