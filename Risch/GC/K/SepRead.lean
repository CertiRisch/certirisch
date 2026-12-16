import Risch.GC.K.Bridge
import Risch.GC.K.Sep

/-!
# ADR 0038 amendment G (W3): the separator readings are place-intrinsic

Adopted from the review of amendment G (`a/RevSep.lean`, review L-1; names without the `rev_`
prefix). For a checked witness (its uniformizer conjunct gives `o + 1 < #ys` for the common
denominator's order `o`), the converse readings of `sep_mem` / `sep_not_mem` hold at any precision
(`sepI_of_mem`, `sepJ_of_not_mem`), and two checked witnesses of one place read every separator the
same way (`sepI_transfer`, `sepJ_transfer`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
open CompPoly Polynomial

section RevConj

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {w : (PlaceWK K W)}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : BasisFacts C B mc) (hμm : (CPolynomial.toPoly w.μ).Monic)

include hmax hμm in
/-- Converse of `sep_mem`: an element of the place has numerator order above the denominator's,
read at any precision for which the denominator's order is visible (`o + 1 < #ys`). -/
lemma sepI_of_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List (Poly K))
    (h1 : sord w.μ T (w.elemSeries C B T u).2 + 1 < w.ys.length)
    (hm : zOC hmax u ∈ placeW hε) :
    sord w.μ T (w.elemSeries C B T u).1 > sord w.μ T (w.elemSeries C B T u).2 := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, -⟩ := sord_approx (T := T) hμm hd
  have hS0 : PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) = 0 := by
    rw [mem_placeIdeal_iff] at hm; exact hm
  have hzero : ∀ k ≤ o, PowerSeries.coeff k (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) = 0 := by
    intro k hk
    have key := constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := k)
      (fun j hj => hd0 j (by omega) (by omega))
    rw [← key, hS0, zero_mul]
  by_contra hcon
  push Not at hcon
  set s := sord w.μ T (w.elemSeries C B T u).1
  have hsT : s < T := by omega
  have hne := (sord_spec w.μ T (w.elemSeries C B T u).1).2 hsT
  apply hne
  rw [← ev_nred_eq_zero hμm, ev_nred hμm, hn s (by omega)]
  exact hzero s hcon

include hmax hμm in
/-- Converse of `sep_not_mem`: an element outside the place has numerator order equal to the
denominator's, read at any precision for which the denominator's order is visible. -/
lemma sepJ_of_not_mem {T : ℕ} (hT : w.ys.length ≤ T) (u : List (Poly K))
    (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (hm : zOC hmax u ∉ placeW hε) :
    sord w.μ T (w.elemSeries C B T u).1 = sord w.μ T (w.elemSeries C B T u).2 := by
  obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hd
  have hS0 : PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) ≠ 0 := by
    rw [mem_placeIdeal_iff] at hm; exact hm
  have hcoef : ∀ k ≤ o, PowerSeries.coeff k (∑ i ∈ Finset.range C.n,
      rhoW w (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * sigmaW hε (yOC C) ^ i) =
      PowerSeries.constantCoeff (sigmaW hε (zOC hmax u)) *
        PowerSeries.coeff k (rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))) := by
    intro k hk
    exact (constantCoeff_mul_coeff (sigma_zOC_mul hε hmax u) (o := k)
      (fun j hj => hd0 j (by omega) (by omega))).symm
  have hoT : o < T := by omega
  have hDo := hdo hoT hoT
  set s := sord w.μ T (w.elemSeries C B T u).1
  obtain ⟨hs0, hs1⟩ := sord_spec w.μ T (w.elemSeries C B T u).1
  -- s ≥ o: the computed coefficients below o vanish
  have hge : o ≤ s := by
    by_contra hlt
    push Not at hlt
    apply hs1 (by omega)
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, hn s (by omega), hcoef s hlt.le,
      hd0 s hlt (by omega), mul_zero]
  -- s ≤ o: the coefficient at o does not vanish
  have hle : s ≤ o := by
    by_contra hlt
    push Not at hlt
    have h0 := hs0 o hlt
    have : ev w.μ (nred w.μ (lget (w.elemSeries C B T u).1 o)) = 0 := by rw [h0, map_zero]
    rw [ev_nred hμm, hn o (by omega), hcoef o le_rfl] at this
    exact (mul_ne_zero hS0 hDo) this
  omega

end RevConj


section RevTransfer

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- The denominator series does not depend on the element. -/
lemma elemSeries_snd (w : (PlaceWK K W)) (T : ℕ) (u u' : List (Poly K)) :
    (w.elemSeries C B T u).2 = (w.elemSeries C B T u').2 := rfl

/-- Every checked witness sees its common denominator's order: `o + 1 < #ys` for every element
(it is the uniformizer conjunct's first half). -/
lemma den_visible {π : (Poly K)} {w : (PlaceWK K W)} (h : checkPlaceK S C B π w = true) (u : List (Poly K)) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 < w.ys.length := by
  rw [elemSeries_snd w _ u w.unif]
  exact (placeCheck_of h).unif.1

/-- **Separator readings transfer between any two checked witnesses of the same place, at any
precisions** ("in `P`" half). G-S3b needs no precision hypothesis for its separators. -/
lemma sepI_transfer (hmax : BasisFacts C B mc) {π π' : (Poly K)} {w w' : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) (h' : checkPlaceK S C B π' w' = true) {R : Ideal (OC C)}
    (hw : ∃ ε : FF C →+* LaurentSeries (Kμ w.μ), IsExpansion C w (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R)
    (hw' : ∃ ε : FF C →+* LaurentSeries (Kμ w'.μ), IsExpansion C w' (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R) (u : List (Poly K))
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 <
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1) :
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 + 1 < w'.ys.length ∧
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 <
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).1 := by
  have pc := placeCheck_of h
  have pc' := placeCheck_of h'
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly w'.μ)) := ⟨S.sound _ _ pc'.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  obtain ⟨ε', hε', hv'⟩ := hw'
  have hmem : zOC hmax u ∈ placeW hε := by
    exact sep_mem hε hmax (monic_of_lc pc.μlc) (by omega) u (den_visible h u) h2
  rw [← eq_placeW hmax pc hε hv, eq_placeW hmax pc' hε' hv'] at hmem
  exact ⟨den_visible h' u,
    sepI_of_mem hε' hmax (monic_of_lc pc'.μlc) (by omega) u (den_visible h' u) hmem⟩

/-- The "a unit at `P`" half. -/
lemma sepJ_transfer (hmax : BasisFacts C B mc) {π π' : (Poly K)} {w w' : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) (h' : checkPlaceK S C B π' w' = true) {R : Ideal (OC C)}
    (hw : ∃ ε : FF C →+* LaurentSeries (Kμ w.μ), IsExpansion C w (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R)
    (hw' : ∃ ε : FF C →+* LaurentSeries (Kμ w'.μ), IsExpansion C w' (RingEquiv.refl _) ε ∧
      IsPlaceValuation C ε R) (u : List (Poly K))
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2) :
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 < w'.ys.length ∧
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).1 =
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
        (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) u).2 := by
  have pc := placeCheck_of h
  have pc' := placeCheck_of h'
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly w'.μ)) := ⟨S.sound _ _ pc'.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  obtain ⟨ε', hε', hv'⟩ := hw'
  have hd := den_visible h u
  have hd' := den_visible h' u
  have hnm : zOC hmax u ∉ placeW hε :=
    sep_not_mem hε hmax (monic_of_lc pc.μlc) (by omega) u (by omega) h2
  rw [← eq_placeW hmax pc hε hv, eq_placeW hmax pc' hε' hv'] at hnm
  exact ⟨by omega,
    sepJ_of_not_mem hε' hmax (monic_of_lc pc'.μlc) (by omega) u (by omega) hnm⟩

end RevTransfer

end Risch.GC.K
