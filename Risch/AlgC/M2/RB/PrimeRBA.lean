import Risch.AlgC.M2.RB.PrimeRB
import Risch.AlgC.M2.Run

/-!
# ADR 0058 part B: M2-S22a `exists_primeOKRBA` (B5's; the signed text, verbatim)

B4's run (`resBranch2`) searches the R-B prime without a base point with `Nat.find`, whose
existence is M2-S22a. **B5 proves it**; B4 merges only together with B5 (the lead, 2026-12-01).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.G5 CompPoly Risch.AlgC.M1

/-- **M2-S22a (new; D1).** Without a base point: Schur for a primitive element of the compositum of
`NF P`, `ℚ(ζₙ)` and `ℚ(α)`, `αⁿ = T(x₀)` (proof only), with part A's M1-S23ᵃ's cofiniteness. -/
theorem exists_primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBA P C.n f gw x₀ p = true := by
  sorry

end Risch.AlgC.M2
