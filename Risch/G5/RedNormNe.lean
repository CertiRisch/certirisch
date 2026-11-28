import Risch.G5.RedNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Risch.G5.Base.RedNormNe

/-!
# G5c milestone 2 (C2a): the norm of a nonzero element is nonzero

Over a field `K`, if `F` has a simple root `a` (`X − a ∣ F`, `(X − a)² ∤ F`) and `n ≥ 1`, then
`Yⁿ − F` is Eisenstein at `(X − a)` in `K[X][Y]`, hence prime (`K[X][Y]` is a UFD). A kernel vector
`c` of the multiplication matrix of `b` gives `(Yⁿ − F) ∣ B·C` with `B = Σ bₖ Yᵏ`, `C = Σ cⱼ Yʲ`
(`row_mulMatG` in `AdjoinRoot`), and both have `Y`-degree `< n`; so `nrmK n F b ≠ 0` when `b ≠ 0`
(`nrmK_ne_zero`).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

end Field

end Risch.G5
