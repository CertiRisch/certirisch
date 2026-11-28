import Risch.G5.RiemDefs
import Risch.G5.RedNorm
import Risch.G5.Base.RiemMap

/-!
# G5c milestone 3 (C3a): `ordK` is invariant under field embeddings (E-S3)

ADR 0038 amendment E, E-S3 (signed off 2026-11-19). For a ring hom `σ : K →+* L` of fields with
`n ≠ 0` in `K`, the order of `Σ bₖ yᵏ` at a point of `yⁿ = F` equals the order of its image at the
image point.

* At `∞`: `nrmK` commutes with `σ` (a determinant, `nrmK_map`), and `natDegree` is preserved.
* At a branch point: the shifted norm maps to the shifted norm (`shiftK_map`), and `PowerSeries.map`
  by a field hom preserves order (`order_map_field`).
* At `η ≠ 0`: on the curve, the image of the branch is the branch (`brK_map`, by `brK_eq`: branches
  are unique when `n` is invertible); off the curve, neither side has a branch (`brK_off`).
-/

namespace Risch.G5

open Polynomial

section MapK

variable {K L : Type*} [Field K] [Field L] (σ : K →+* L)

end MapK

end Risch.G5
