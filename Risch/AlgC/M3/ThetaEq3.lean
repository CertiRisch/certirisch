import Risch.AlgC.M2.RB.ResListedK
import Risch.AlgC.M3.K1Texts3

/-!
# ADR 0060 stage S4: `exists_theta_eq3`

M2's `exists_theta_eq_of` (generalized in place at S3) at K1's `checkC01_mcPow3`. It reads no
`[IsAlgClosed Ck]`; the pin omits it (lead, §11i), so the K1 text is stronger than its original.
-/

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries
open scoped Differential
open Risch.AlgC.M3
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)
omit [IsAlgClosed Ck] in
/-- **M3-K1-exists_theta_eq (`exists_theta_eq`; source: M1's 'exists_theta' with its root named).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_theta_eq3 {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (fw : FibreW) (hfw : checkFibre inp.C (powB inp.C.n) fw = true) (i : Fin fw.places.length)
    (hys : 0 < (fw.places.get i).ys.length) (v : HeightOneSpectrum (OC inp.C))
    (hv : PlaceIs inp.C (fw.places.get i) v.asIdeal) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) :
    ∃ θ : Ck, θ = (p.φ (embR R (zOC (checkC01_basis (checkC01_mcPow3 inp.C hS))
        (fw.places.get i).resgen).1)).coeff 0 ∧
      (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      evθ θ (fw.places.get i).α = (p.φ R.x).coeff 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) = (p.φ R.y).coeff 0 := by
  exact exists_theta_eq_of (checkC01_mcPow3 inp.C hS) R p fw hfw i hys v hv k hk hD
end Risch.AlgC.M1
end

