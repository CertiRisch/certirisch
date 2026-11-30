import Risch.K0.DivToK
import Risch.GC.Div.Defs

/-!
# Divisors: the valuation bridge (ADR 0029, stage G3a)

For a height-one prime `v` of `OC C` with G2's valuation identity (`IsPlaceValuation C ε v`), and an
expansion that is integral on `OC C`, Mathlib's valuation is `exp (-ord_t ∘ ε)`:
`v(z) ≤ exp k ↔ -k ≤ orderTop (ε z)` (`valuation_le_iff`; the G3 prototype's `Bridge.lean`, restated
for `v`). A checked place's expansion is integral on `OC C` (`orderTop_nonneg`).
-/

namespace Risch.GC

open IsDedekindDomain Polynomial CompPoly

section General

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {R : Type} [Field R]
  {ε : FF C →+* LaurentSeries R}

/-- Two ideals with the same valuation identity are equal (the case `k = 1`). -/
lemma isPlaceValuation_unique {P Q : Ideal (OC C)} (h1 : IsPlaceValuation C ε P)
    (h2 : IsPlaceValuation C ε Q) : P = Q :=
  Risch.GC.K.isPlaceValuation_unique h1 h2

variable (v : HeightOneSpectrum (OC C))

lemma intValuation_eq (hv : IsPlaceValuation C ε v.asIdeal)
    (hint : ∀ a : OC C, (0 : WithTop ℤ) ≤ (ε a.1).orderTop) (a : OC C) (ha : a ≠ 0) :
    v.intValuation a = WithZero.exp (-(ε a.1).order) :=
  Risch.GC.K.intValuation_eq v hv hint a ha

/-- **The bridge** (the prototype's `valuation_le_iff`, for `v`). -/
theorem valuation_le_iff (hv : IsPlaceValuation C ε v.asIdeal)
    (hint : ∀ a : OC C, (0 : WithTop ℤ) ≤ (ε a.1).orderTop) (z : FF C) (k : ℤ) :
    v.valuation (FF C) z ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (ε z).orderTop :=
  Risch.GC.K.valuation_le_iff v hv hint z k

end General

section Witness

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

include hε in
/-- A checked place's expansion is integral on `OC C`: `ord ε(a) ≥ 0`. -/
lemma orderTop_nonneg (a : OC C) : (0 : WithTop ℤ) ≤ (ε a.1).orderTop :=
  Risch.GC.K.orderTop_nonneg (Risch.K0.Wrap.isExp_toK hε) a

end Witness

/-! ## A listed witness names exactly one prime -/

section Fibre

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- The valuation ideal of any expansion with witness `wᵢ`'s data is `placeW` of it. -/
lemma eq_placeW {π : PQ} {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hmax : BasisFacts C B mc) (pc : PlaceCheck C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    {R : Ideal (OC C)} (hR : IsPlaceValuation C ε R) : R = placeW hε :=
  Risch.GC.K.eq_placeW (Risch.K0.Wrap.basisFacts_toK hmax) (Risch.K0.Wrap.placeCheck_toK pc)
    (Risch.K0.Wrap.isExp_toK hε) hR

/-- In a checked fibre with S8's family `P`: an ideal that is the valuation ideal of some
expansion with `wᵢ`'s data is `P i` (the separators tell the places apart). -/
lemma eq_of_expansion (hmax : BasisFacts C B mc) (fw : FibreW) (h : checkFibre C B fw = true)
    (P : Fin fw.places.length → Ideal (OC C))
    (hP : ∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i))
    (hcomp : ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
      ∃ i, Q = P i)
    (i : Fin fw.places.length)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))}
    (hε : IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε) {R : Ideal (OC C)}
    (hR : IsPlaceValuation C ε R) : R = P i := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hl : (Risch.GC.K.FibreW.toK fw).places.length = fw.places.length := by
    simp [Risch.GC.K.FibreW.toK]
  let e : Fin (Risch.GC.K.FibreW.toK fw).places.length → Fin fw.places.length := Fin.cast hl
  have hg : ∀ j, (Risch.GC.K.FibreW.toK fw).places.get j = Risch.GC.K.PlaceW.toK (fw.places.get (e j)) := by
    intro j
    have h := Risch.K0.Wrap.get_toK fw (e j)
    rwa [show Fin.cast (by simp [Risch.GC.K.FibreW.toK]) (e j) = j from Fin.ext rfl] at h
  have hP' : ∀ j, ∃ ε' : FF C →+* LaurentSeries
      (AdjoinRoot (CPolynomial.toPoly ((Risch.GC.K.FibreW.toK fw).places.get j).μ)),
      Risch.GC.K.IsExpansion C ((Risch.GC.K.FibreW.toK fw).places.get j) (RingEquiv.refl _) ε' ∧
        IsPlaceValuation C ε' (P (e j)) := by
    intro j
    obtain ⟨ε', h1, h2⟩ := hP (e j)
    rw [hg j]; exact ⟨ε', Risch.K0.Wrap.isExp_toK h1, h2⟩
  have hc' : ∀ Q : Ideal (OC C), Q.IsPrime →
      Q.LiesOver (Ideal.span {CPolynomial.toPoly (Risch.GC.K.FibreW.toK fw).π}) → ∃ j, Q = P (e j) := by
    intro Q hQ hQl
    obtain ⟨k, hk⟩ := hcomp Q hQ hQl
    exact ⟨Fin.cast hl.symm k, by rw [hk]; rfl⟩
  have key : ∀ {ε' : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly
      ((Risch.GC.K.FibreW.toK fw).places.get (Fin.cast hl.symm i)).μ))},
      Risch.GC.K.IsExpansion C ((Risch.GC.K.FibreW.toK fw).places.get (Fin.cast hl.symm i))
        (RingEquiv.refl _) ε' → ∀ {R : Ideal (OC C)}, IsPlaceValuation C ε' R → R = P (e (Fin.cast hl.symm i)) :=
    Risch.GC.K.eq_of_expansion (S := Risch.GC.K.irrQZ) (Risch.K0.Wrap.basisFacts_toK hmax) _ h
      (fun j => P (e j)) hP' hc' (Fin.cast hl.symm i)
  rw [hg] at key
  exact key (Risch.K0.Wrap.isExp_toK hε) hR

end Fibre

end Risch.GC
