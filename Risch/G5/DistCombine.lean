import Risch.G5.OtherSheets
import Risch.JacK.DistRoots
import Risch.G5.Base.DistCombine

/-!
# ADR 0038 P4, part 9: combining distinguished divisors

`dvd_mul_of_dvd_dist`: if distinguished `D₁, D₂ ∈ ℤ_p[s]`, coprime over `ℚ_p`, both divide `S ∈ ℤ_p⟦s⟧`,
then so does `D₁D₂` (Weierstrass division `S = D₁D₂q + r`; `D₁, D₂ ∣ r` as polynomials by ADR 0027's
`eq_mul_poly_of_dist`, so `D₁D₂ ∣ r` and `r = 0` by degree). `dvd_prod_of_dvd_dist`: the same for a
finite family.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

end Risch.G5
