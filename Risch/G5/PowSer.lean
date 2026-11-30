import Risch.G5.ResStep
import Risch.G5.TaylorPrefix
import Risch.G5.Base.PowSer

/-!
# ADR 0038 P7, part 1: `powSer` computes `F^α`

`Risch.G5.K.powSer_specσ`: if `F(0) = 1`, `G(0) = 1` and `F·G′ = α·F′·G` (power series over a field of
characteristic `0`), then the first `K` entries of `powSer α F K` are `G`'s coefficients, as long as
the list `F` agrees with the series `F` below `K`. (`powSer`'s step is the coefficient recurrence
`(k + 1)·G_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·G_{k−i}` of the differential equation.)
-/

namespace Risch.G5

open Polynomial

/-- The new coefficient of `psStep` (G5b's step of `powSer`). -/
def pwRec (α : ℚ) (F s : List ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)

variable {K : Type*} [Field K] [CharZero K]

end Risch.G5
