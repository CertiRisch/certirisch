import Risch.NumField.Irreducible
import Risch.GC.Places.Defs

/-!
# ADR 0033 N3: irreducibility in the place check (S3a, S3b)

ADR 0025 Amendment 2 / ADR 0033 N3 (signed off 2026-11-15): `checkPlace` certifies `π` and `μ` by
`checkIrrQZ g c z := checkIrrQ g c || (z = some z' ∧ checkIrrZ g z')` (P1, in
`Risch/GC/Places/Defs.lean`).

* **S3a** `irreducible_of_checkIrrQZ`: the same conclusion as ADR 0025's S2.
* `monic_of_checkIrrQZ`: as `monic_of_checkIrrQ` (both disjuncts check `leadingCoeff == 1`).
* **S3b** (in-place form) `checkIrrQZ_none`: with no `ZCert`, `checkIrrQZ` is `checkIrrQ`, so with
  `πZ = μZ = none` the amended `checkPlace` (and `checkFibre`, whose text is unchanged) is `main`'s.
  ADR 0033's draft stated S3b/S3d against a copy of `main`'s check in a draft namespace; amended in
  place, that copy no longer exists, and this is the equation they reduce to.
-/

namespace Risch.GC

/-- **S3a (ADR 0033 N3).** -/
theorem irreducible_of_checkIrrQZ (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert)
    (h : checkIrrQZ g c z = true) : Irreducible (CompPoly.CPolynomial.toPoly g) := by
  unfold checkIrrQZ at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact irreducible_of_checkIrrQ g c h
  · cases z with
    | none => simp at h
    | some z => exact Risch.NumField.irreducible_of_checkIrrZ g z h

/-- Monicity, as `monic_of_checkIrrQ`. -/
lemma monic_of_checkIrrQZ {g : PQ} {c : IrrCert} {z : Option Risch.NumField.ZCert}
    (h : checkIrrQZ g c z = true) : (CompPoly.CPolynomial.toPoly g).Monic := by
  unfold checkIrrQZ at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [checkIrrQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
    rw [Polynomial.Monic.def, ← CompPoly.CPolynomial.leadingCoeff_toPoly, h.1.1]
  · cases z with
    | none => simp at h
    | some z =>
      simp only [Risch.NumField.checkIrrZ, Bool.and_eq_true, beq_iff_eq] at h
      rw [Polynomial.Monic.def, ← CompPoly.CPolynomial.leadingCoeff_toPoly, h.1.1]

/-- **S3b (ADR 0033 N3, in-place form).** With no `ZCert`, the amended conjunct is `main`'s. -/
@[simp] theorem checkIrrQZ_none (g : PQ) (c : IrrCert) : checkIrrQZ g c none = checkIrrQ g c := by
  simp [checkIrrQZ]

end Risch.GC
