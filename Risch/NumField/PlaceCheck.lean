import Risch.GC.Places.Ideal

/-!
# ADR 0033 N3: what a passing place check gives (S3c)

**S3c** `checkPlace_irr`: the amended `checkPlace` (ADR 0025 Amendment 2) certifies the fibre
polynomial `π` and the residue polynomial `μ` irreducible, through `irreducible_of_checkIrrQZ` (S3a)
whichever branch (`checkIrrQ` or `checkIrrZ`) passed. This is what every proof downstream of
`PlaceCheck` reads.
-/

namespace Risch.GC

/-- **S3c (ADR 0033 N3).** -/
theorem checkPlace_irr (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW)
    (h : checkPlace C B π w = true) :
    Irreducible (CompPoly.CPolynomial.toPoly π) ∧ Irreducible (CompPoly.CPolynomial.toPoly w.μ) :=
  ⟨irreducible_of_checkIrrQZ _ _ _ (placeCheck_of h).πIrr,
    irreducible_of_checkIrrQZ _ _ _ (placeCheck_of h).μIrr⟩

end Risch.GC
