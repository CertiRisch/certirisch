import Risch.G5.IntBasis
import Risch.GCInt.Witnessed
import Risch.G5.Base.Branch

/-!
# ADR 0038 P3b, part 1: `n`-th-root branches and specialized expansions

* `pow_eq_pow_unique`: two power series over a field of characteristic `0` with the same `n`-th
  power and the same nonzero constant term are equal.
* The specialization `ε′ = lmap σ ∘ ε` of a witnessed expansion at a root `z₀` of `μ` in a field
  `L` (`σ : ℚ(θ) → L`, `θ ↦ z₀`), and its order on `OC C`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

section Spec

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}
  {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))} {P : Ideal (OC C)}
  (hv : IsPlaceValuation C ε P) {L : Type*} [Field L] (σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* L)

end Spec

end Risch.G5
