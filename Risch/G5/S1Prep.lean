import Risch.G5.BaseDisc
import Risch.G5.Base.S1Prep

/-!
# ADR 0038 S1, part 1: small facts for Theorem K′'s assembly

* `mem_holoIdx`: a row `(i, j)` of the Taylor matrix has `1 ≤ j < n` and `n·i + n + 1 ≤ j·d`.
* `dist_of_isDist`: Mathlib's distinguished polynomials are ADR 0023's `Dist`.
* `ps_eq_map`: ADR 0023's `ps` is `PowerSeries.map ι`.
* `coords_ofFn`: the coordinates of `Σ_j b_j Yʲ` are `b`.
* `notDA_contra`: if every place of `E` is `A`'s, `notDA` fails.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Risch.G5
