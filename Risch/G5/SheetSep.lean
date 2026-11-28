import Risch.G5.InfBound
import Risch.G5.Base.SheetSep

/-!
# ADR 0038 P4, part 15: separating the sheets

`sheets_sep`: over a domain `R` with `n` a unit and `ζ` a primitive `n`-th root of unity, if
`Σ_j ζ^{rj}·F_j` has its first `K` coefficients in an ideal `I` for every `r < n`, so does every `F_j`
(`Σ_r ζ^{r(n−k)}·S_r = n·F_k`: the Vandermonde system in `ζʳ` is inverted by the character sums).
`coeff_mul_mem`: the first `K` coefficients of `F·G` lie in `I` when those of `F` do.
-/

namespace Risch.G5

open PowerSeries

end Risch.G5
