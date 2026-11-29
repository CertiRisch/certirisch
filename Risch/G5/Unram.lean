import Risch.G5.Points
import Risch.G5.K.Unram
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 6: a place through a point with `y ≠ 0` is unramified

If `σ : ℚ(θ) → L` (characteristic `0`) sends `ys₀` to `η ≠ 0`, then `e_w = 1` (`e_eq_one`): modulo
`tᵉ` the specialized expansion is constant on `OC` (`x ≡ σα`, and `y ≡ η` because `y` is the `n`-th
root of `f(σα + c tᵉ) ≡ f(σα)` with unit constant term `η`); but the uniformizer has order exactly `1`.
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

include hε in
/-- **Unramified at a point with `y ≠ 0`.** -/
theorem e_eq_one (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : BasisFacts C B mc)
    (pc : PlaceCheck C B π w) (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L]
    (σ : Kμ w.μ →+* L) (hη : σ (ev w.μ (lget w.ys 0)) ≠ 0) : w.e = 1 :=
  Risch.G5.K.e_eq_oneK (Risch.K0.Wrap.isExp_toK hε) f hf ⟨gw.s, gw.t⟩ hgw
    (Risch.K0.Wrap.basisFacts_toK hmax) (Risch.K0.Wrap.placeCheck_toK pc) hys σ hη

end Risch.G5
