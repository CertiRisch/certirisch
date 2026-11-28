import Risch.G5.K.Defs
import Risch.G5.Base.RedGood

/-!
# K0-3: G5c milestone 2 (C2a) over `K`, the two declarations scope (a) reaches

`exists_simple_root` (over any algebraically closed field) is `main`'s, reused (`Risch.G5`).
`bezout_toPolyK` is `main`'s `bezout_toPoly` with `ℚ` replaced by `K` (no map, no reading).
-/

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K]

lemma bezout_toPolyK {f : Poly K} {gw : GoodWK K}
    (h : gw.s * f + gw.t * CPolynomial.derivative f = 1) :
    CPolynomial.toPoly gw.s * CPolynomial.toPoly f +
      CPolynomial.toPoly gw.t * derivative (CPolynomial.toPoly f) = 1 := by
  have := congrArg CPolynomial.toPoly h
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this

end Risch.G5.K
