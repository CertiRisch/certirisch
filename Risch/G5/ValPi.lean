import Risch.G5.Defs
import Risch.GC.Div.Bridge
import Risch.GC.Places.Ideal

/-!
# ADR 0038 P3e: `π`'s order at a listed place

At a place `v` witnessed by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`
(`val_piHat`). The expansion `ε` of `PlaceIs` has `ord ε(π) = e_w` (`X_pow_dvd_rho_pi`), and the
valuation bridge (`Bridge.intValuation_eq`) reads the order through `ε`. On a checked fibre `π` is
monic (`monic_of_checkIrrQZ`), so `π̂ = π`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

/-- On a checked fibre, `π` is monic: `piHat π = π`. -/
lemma piHat_of_monic (π : PQ) (hm : (CPolynomial.toPoly π).Monic) :
    piHat π = algebraMap ℚ[X] (RatFunc ℚ) (CPolynomial.toPoly π) := by
  unfold piHat
  rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly, hm.coeff_natDegree, inv_one,
    map_one, one_mul]

/-- The fibre and place checks from a checked support. -/
lemma placeCheck_of_supp (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) :
    checkMax C B mc = true ∧ checkFibre C B fw = true ∧ PlaceCheck C B fw.π w := by
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hsupp
  have hfib := hsupp.1.1.1.2 fw hfw
  exact ⟨hsupp.1.1.1.1.1, hfib, placeCheck_of ((checkFibre_spec hfib).1 w hwf)⟩

/-- `placeCheck_of_supp` on support facts (route (b); restated: `BasisFacts` in place of `checkMax`). -/
lemma placeCheck_of_supp_of (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) :
    BasisFacts C B mc ∧ checkFibre C B fw = true ∧ PlaceCheck C B fw.π w :=
  ⟨hsupp.fin, hsupp.fibs fw hfw, placeCheck_of ((checkFibre_spec (hsupp.fibs fw hfw)).1 w hwf)⟩

/-- **P3e (the bridge: `π`'s order at a listed place;** v3, re-review M-1). At a place `v` witnessed
by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`. Step 2 uses it for
`ord_v u_E ≥ E(v)` at `E`'s places of degree > 1 (no `ℚ_p`-point, so P3b does not apply). Proof
(brief check L-1): `fibre_complete` (ADR 0029 S8) identifies `v.asIdeal` with the fibre's `P i` for
`w` (`eq_of_expansion`, as in `placeIs_inj`), and its `ramificationIdx = e_w` gives the order. -/
theorem val_piHat_of (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (piHat fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  obtain ⟨-, -, pc⟩ := placeCheck_of_supp_of C B mc Bi mci s hsupp fw hfw w hwf
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  rw [piHat_of_monic _ (monic_of_checkIrrQZ pc.πIrr)]
  set a : OC C := algebraMap ℚ[X] (OC C) (CPolynomial.toPoly fw.π)
  have ha1 : (a : FF C) = algebraMap (RatFunc ℚ) (FF C)
      (algebraMap ℚ[X] (RatFunc ℚ) (CPolynomial.toPoly fw.π)) := by
    rw [← IsScalarTower.algebraMap_apply]; rfl
  have hπ0 : CPolynomial.toPoly fw.π ≠ 0 := (irreducible_of_checkIrrQZ _ _ _ pc.πIrr).ne_zero
  have ha0 : a ≠ 0 := by
    intro h
    exact hπ0 (FaithfulSMul.algebraMap_injective ℚ[X] (OC C) (by rw [map_zero]; exact h))
  have hεa : ε (a : FF C) = HahnSeries.ofPowerSeries ℤ _ (rhoW w (CPolynomial.toPoly fw.π)) := by
    rw [← eps_algebraMap hε]; rfl
  have hord : (ε (a : FF C)).order = w.e := by
    rw [hεa]
    have h1 := (ofPS_order_iff (rhoW w (CPolynomial.toPoly fw.π)) w.e).2
      ((X_pow_dvd_rho_pi pc w.e).2 le_rfl)
    have h2 := mt (ofPS_order_iff (rhoW w (CPolynomial.toPoly fw.π)) (w.e + 1)).1
      (fun h => absurd ((X_pow_dvd_rho_pi pc (w.e + 1)).1 h) (by omega))
    push Not at h2
    rcases h1 with h | h
    · exact absurd h h2.1
    · have := h2.2; push_cast at this ⊢; omega
  show v.valuation (FF C) _ = _
  rw [← ha1]
  show v.valuation (FF C) (algebraMap (OC C) (FF C) a) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_eq v hv (orderTop_nonneg hε) a ha0, hord]

theorem val_piHat (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (piHat fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  classical
  exact val_piHat_of (hsupp := checkSupp_facts _ hsupp) (C := C) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (v := v) (hw := hw)

end Risch.G5
