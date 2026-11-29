import Risch.G5.DiscRoots

/-!
# ADR 0038 P3c, part 5: the fibre polynomial over `ℚ̄_p`

At a witnessed place on one sheet (`Risch.G5.K.alpha_injOnσ`), `θ ↦ α(θ)` maps the `deg μ` roots of `μ`
injectively into the roots of `π`, so `deg μ ≤ deg π` (`Risch.G5.K.natDegree_mu_leσ`); when they are equal,
`π = ∏_θ (X − α(θ))` over `ℚ̄_p` (`Risch.G5.K.map_pi_eq_prodσ`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
