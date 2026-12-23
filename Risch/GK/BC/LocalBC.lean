import Risch.GK.BC.CheckBC
import Risch.GK.BC.ExpBC
import Risch.GK.BC.Bases
import Risch.AlgC.M2.Points
import Risch.AlgC.M2.PointsW
import Risch.GC.K.Ideal
/-!
# ADR 0065 GK group 4: a witnessed place's base change along `φ` names a place lying over it (generic
`Risch/AlgC/M2/LocalBC.lean`'s `lb_exists_place_bc`; the ℚ lemma is its instance)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC
open Polynomial CompPoly Risch.GC IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]
theorem lb_exists_place_bc (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (C : Curve K₀)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (B : OrderBasis K₀) (mc : MaxCert K₀)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μk πj : Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CPolynomial.toPoly πj))
    (hroot : nred μk (sevalQ μk 1 πj [(CM.pm φ) w.α]).head! = 0) :
    ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)),
      Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk πj) Q.asIdeal ∧
      LiesOver C φ (.inl Q) (.inl P) 1 := by
  have pc0 := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S₀.sound _ _ pc0.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly μk)) := ⟨hμkirr⟩
  obtain ⟨ε, hε, hPv⟩ := hP
  have hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly ((CM.pm φ) w.c)) ≠ 0 :=
    ebc_hc_of φ hdvd (Risch.GC.K.ev_c_ne (Risch.GC.K.monic_of_lc pc0.μlc) pc0.c_unit)
  obtain ⟨εK, hmap, hεK⟩ := ebc_exists_expansion φ C S πj hdvd hc pc0.e_pos hε
  have hwk := checkPlaceK_bcAt φ S₀ S C B π w hw μk πj hμk hμkirr hdvd hπj hπjirr hroot
  have pck := Risch.GC.K.placeCheck_of hwk
  have := Risch.GC.K.placeW_isMaximal hεK pck
  obtain ⟨hu1, hu2⟩ := Risch.GC.K.unif_facts hεK hmaxK pck
  have hval := Risch.GC.K.isPlaceValuation_of_uniformizer _ _ _
    (Risch.GC.K.zOC hmaxK ((PlaceWK.bcAt φ) S w μk πj).unif) hu1 hu2
  have hlo := Risch.GC.K.placeW_liesOver hεK pck
  have hne : Risch.GC.K.placeW hεK ≠ ⊥ := by
    intro h0
    have hmem : CPolynomial.toPoly πj ∈ (Risch.GC.K.placeW hεK).under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap, h0, Ideal.mem_bot] at hmem
    exact hπjirr.ne_zero (Risch.GC.K.algebraMap_OC_injective _ (hmem.trans (map_zero _).symm))
  let Q : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)) :=
    ⟨Risch.GC.K.placeW hεK, Ideal.IsMaximal.isPrime inferInstance, hne⟩
  exact ⟨Q, ⟨εK, hεK, hval⟩, ebc_liesOver φ C S πj hdvd hε hmap hεK P hPv Q hval⟩


end Risch.GK.BC
