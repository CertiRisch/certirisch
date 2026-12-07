import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.M1.HermOf

/-!
# ADR 0060 stage S3: the finite fibres and Hermite reduction on K1

Generated K1 texts proved from milestone 1's lemmas generalized in place (`checkFibre_fibreOfN_of`,
`fibreOf_places_of`, `checkHerm_hermOf_of`): their inputs are `superF C = some T`, a Bézout relation
for `T, T′` (squarefree `T`), and the irreducibility of `yⁿ − T`; none reads `gcd(n, deg T)`.
Carries to class P unchanged except `kumSqf_data` (cyclic-specific: reads `kumSqf`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- **Cyclic-specific.** `kumSqf`'s data: `T`, its Bézout relation with `T′`, `n ≥ 2`, `deg T ≥ 2`. -/
lemma kumSqf_data {C : Curve} (h : kumSqf C = true) :
    ∃ T s t : PQ, superF C = some T ∧ s * T + t * CPolynomial.derivative T = 1 ∧
      2 ≤ C.n ∧ 2 ≤ T.natDegree := by
  cases hT : superF C with
  | none => simp [kumSqf, hT] at h
  | some T =>
    obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape h hT
    have hsq : sqfreeQ T = true := by
      unfold kumSqf at h; simp only [hT, Bool.and_eq_true] at h; exact h.1
    have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq; rw [beq_iff_eq] at hsq
    exact ⟨T, _, _, rfl, (hb.symm.trans hsq :), hn2, hd2⟩

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-checkFibre_fibreOfN (`checkFibre_fibreOfN`; source: M1-S5ᴺ [amendment D; M1-S5 at every precision 'N ≥ 2']).** Generated K1 text (ADR 0060 part 2). -/
theorem checkFibre_fibreOfN3 (F : FactorDeliverable) (C : Curve) (h : kumSqf C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) (fibreOfN F C π N) = true := by
  obtain ⟨T, s, t, hT, hbez, -, -⟩ := kumSqf_data h
  exact checkFibre_fibreOfN_of F hT hbez π hπ hirr N hN
end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-checkFibre_fibreOf (`checkFibre_fibreOf`; source: M1-S5 [P3 complete, finite; against the power basis]).** Generated K1 text (ADR 0060 part 2). -/
theorem checkFibre_fibreOf3 (F : FactorDeliverable) (C : Curve) (h : kumSqf C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    checkFibre C (powB C.n) (fibreOf F C π) = true := by
  exact checkFibre_fibreOfN3 F C h π hπ hirr 2 le_rfl
end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-fibreOf_places (`fibreOf_places`; source: M1-S5c [amendment B; the spike's corollary]).** Generated K1 text (ADR 0060 part 2). -/
theorem fibreOf_places3 (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : kumSqf C = true) (π : PQ) (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    ∃ P : Fin (fibreOf F C π).places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly ((fibreOf F C π).places.get i).μ)),
        IsExpansion C ((fibreOf F C π).places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = ((fibreOf F C π).places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃ i, Q = P i := by
  obtain ⟨T, s, t, hT, hbez, -, -⟩ := kumSqf_data h
  exact fibreOf_places_of F hT hbez π hπ hirr
end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M1
open CompPoly Risch.GC Risch.GCInt Risch.G5
open Polynomial
open Polynomial UniqueFactorizationMonoid EuclideanDomain
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-checkHerm_hermOf (`checkHerm_hermOf`; source: M1-S7 [P4 complete]).** Generated K1 text (ADR 0060 part 2). -/
theorem checkHerm_hermOf3 (C : Curve) (h : kumSqf C = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf h
  obtain ⟨-, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape h hT
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf_kum C h)⟩
  exact checkHerm_hermOf_of hT hsq (by omega) g hg
end Risch.AlgC.M1
end
