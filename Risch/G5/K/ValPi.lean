import Risch.G5.K.Internal
import Risch.GC.K.Bridge
import Risch.GC.K.Ideal

/-!
# K0-3 (G5 `ValPi` over `K`): `π`'s order at a listed place

At a place `v` witnessed by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`
(`val_piHatK`). The expansion `ε` of `Risch.GC.K.PlaceIs` has `Risch.GC.K.ord ε(π) = e_w` (`Risch.GC.K.X_pow_dvd_rho_pi`), and the
valuation bridge (`Bridge.intValuation_eq`) reads the order through `ε`. On a checked fibre `π` is
monic (`monic_of_checkIrrQZ`), so `π̂ = π`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)

open Risch.GCInt CompPoly IsDedekindDomain Polynomial

/-- On a checked fibre, `π` is monic: `piHatK π = π`. -/
lemma piHat_of_monicK (π : (Poly K)) (hm : (CPolynomial.toPoly π).Monic) :
    piHatK π = algebraMap K[X] (RatFunc K) (CPolynomial.toPoly π) := by
  unfold piHatK
  rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly, hm.coeff_natDegree, inv_one,
    map_one, one_mul]

/-- The fibre and place checks from a checked support. -/
lemma placeCheck_of_suppK (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hsupp : checkSuppK S C B mc Bi mci s = true) (fw : (FibreWK K W)) (hfw : fw ∈ s.fins)
    (w : (PlaceWK K W)) (hwf : w ∈ fw.places) :
    checkMax C B mc = true ∧ checkFibreK S C B fw = true ∧ Risch.GC.K.PlaceCheck S C B fw.π w := by
  simp only [checkSuppK, Bool.and_eq_true, List.all_eq_true] at hsupp
  obtain ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, -⟩, -⟩, -⟩ := hsupp
  have hfib : checkFibreK S C B fw = true := h3 fw hfw
  exact ⟨h1, hfib, Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfib).1 w hwf)⟩

/-- `placeCheck_of_suppK` on support facts (route (b); restated: `Risch.GC.K.BasisFacts` in place of `checkMax`). -/
lemma placeCheck_of_supp_ofK (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : (FibreWK K W)) (hfw : fw ∈ s.fins)
    (w : (PlaceWK K W)) (hwf : w ∈ fw.places) :
    Risch.GC.K.BasisFacts C B mc ∧ checkFibreK S C B fw = true ∧ Risch.GC.K.PlaceCheck S C B fw.π w :=
  ⟨hsupp.fin, hsupp.fibs fw hfw,
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsupp.fibs fw hfw)).1 w hwf)⟩

/-- **P3e (the bridge: `π`'s order at a listed place;** v3, re-review M-1). At a place `v` witnessed
by `w ∈ fw.places` of a checked support, `ord_v π̂_fw(x) = e_w`. Step 2 uses it for
`ord_v u_E ≥ E(v)` at `E`'s places of degree > 1 (no `ℚ_p`-point, so P3b does not apply). Proof
(brief check L-1): `Risch.GC.K.fibre_complete` (ADR 0029 S8) identifies `v.asIdeal` with the fibre's `P i` for
`w` (`Risch.GC.K.eq_of_expansion`, as in `Risch.GC.K.placeIs_inj`), and its `ramificationIdx = e_w` gives the order. -/
theorem val_piHat_ofK (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : (FibreWK K W)) (hfw : fw ∈ s.fins)
    (w : (PlaceWK K W)) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hw : Risch.GC.K.PlaceIs C w v.asIdeal) :
    Risch.GC.K.Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (piHatK fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  obtain ⟨-, -, pc⟩ := placeCheck_of_supp_ofK C B mc Bi mci s hsupp fw hfw w hwf
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hw
  rw [piHat_of_monicK _ (monic_of_lc pc.πlc)]
  set a : Risch.GC.K.OC C := algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly fw.π)
  have ha1 : (a : FF C) = algebraMap (RatFunc K) (FF C)
      (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly fw.π)) := by
    rw [← IsScalarTower.algebraMap_apply]; rfl
  have hπ0 : CPolynomial.toPoly fw.π ≠ 0 := (S.sound _ _ pc.πIrr).ne_zero
  have ha0 : a ≠ 0 := by
    intro h
    exact hπ0 (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C) (by rw [map_zero]; exact h))
  have hεa : ε (a : FF C) = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.rhoW w (CPolynomial.toPoly fw.π)) := by
    rw [← Risch.GC.K.eps_algebraMap hε]; rfl
  have hord : (ε (a : FF C)).order = w.e := by
    rw [hεa]
    have h1 := (Risch.GC.K.ofPS_order_iff (Risch.GC.K.rhoW w (CPolynomial.toPoly fw.π)) w.e).2
      ((Risch.GC.K.X_pow_dvd_rho_pi pc w.e).2 le_rfl)
    have h2 := mt (Risch.GC.K.ofPS_order_iff (Risch.GC.K.rhoW w (CPolynomial.toPoly fw.π)) (w.e + 1)).1
      (fun h => absurd ((Risch.GC.K.X_pow_dvd_rho_pi pc (w.e + 1)).1 h) (by omega))
    push Not at h2
    rcases h1 with h | h
    · exact absurd h h2.1
    · have := h2.2; push_cast at this ⊢; omega
  show v.valuation (FF C) _ = _
  rw [← ha1]
  show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) a) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    Risch.GC.K.intValuation_eq v hv (Risch.GC.K.orderTop_nonneg hε) a ha0, hord]

theorem val_piHatK (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (hsupp : checkSuppK S C B mc Bi mci s = true) (fw : (FibreWK K W)) (hfw : fw ∈ s.fins)
    (w : (PlaceWK K W)) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hw : Risch.GC.K.PlaceIs C w v.asIdeal) :
    Risch.GC.K.Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (piHatK fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  classical
  exact val_piHat_ofK (hsupp := Risch.GC.K.checkSupp_facts _ hsupp) (C := C) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (v := v) (hw := hw)

end Risch.G5.K
