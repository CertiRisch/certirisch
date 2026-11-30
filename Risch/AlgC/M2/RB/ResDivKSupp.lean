import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.AlgC.M2.B3
import Risch.AlgC.M2.FibreW
import Risch.G5.K.WFibre2

/-!
# ADR 0058 part B, B3: `resDivNF`'s support satisfies `SuppFacts` (towards M2-S19K)

Part A's base-change place theory (`M2/B3.lean`, `M2/LocalBC.lean`: the base-changed witnesses
`PlaceWK.bcAt` check, name the places over each ℚ-place, all of index 1, distinct for distinct
factors) gives the `Kᵢ`-fibres' places; the count `Σ e·f = n` is Dedekind's (as part A's
`exists_fibreW_of'`); the computed separators pass by their semantic readings
(`mem_iff_reading_of`, `notmem_reading_of`).

Part 1: `bcW` is part A's `bcAt`; the factor data; `pickPi`'s choice.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open IsDedekindDomain

section Basic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `bcW` is part A's `PlaceWK.bcAt` at any unit-witness system. -/
lemma bcW_eq_bcAt (S : IrrCertSystem K Unit) (w : PlaceW) (μk πj : Poly K) :
    bcW w μk πj = PlaceWK.bcAt S (Risch.GC.K.PlaceW.toK w) μk πj := rfl

lemma rootTest_iff (μk πj α : Poly K) :
    rootTest μk πj α = true ↔ nred μk (sevalQ μk 1 πj [α]).head! = 0 := by
  simp [rootTest]

/-- `pickPi` returns a listed factor passing the root test, when one exists. -/
lemma pickPi_spec (πs : List (Poly K)) (μk α : Poly K) (h : ∃ πj ∈ πs, rootTest μk πj α = true) :
    pickPi πs μk α ∈ πs ∧ rootTest μk (pickPi πs μk α) α = true := by
  obtain ⟨πj, hπj, hr⟩ := h
  have hsome : (πs.find? (rootTest μk · α)).isSome := List.find?_isSome.2 ⟨πj, hπj, hr⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hq
  have hok := List.find?_some hq
  simp only [pickPi, hq, Option.getD_some]
  exact ⟨hmem, hok⟩

end Basic

section Places

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- M1's support's place witnesses check (in the generic form, on the power basis). -/
lemma witness_checkK (F : FactorDeliverable) {inp : AlgInput} (hS : S2 inp)
    [Fact (Irreducible inp.C.toPolyK)] (fw : FibreW) (hfw : fw ∈ (resDivOf F inp).2.1.fins)
    (w : PlaceW) (hw : w ∈ fw.places) :
    Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ inp.C (powB inp.C.n) fw.π (Risch.GC.K.PlaceW.toK w) = true := by
  have hsF := checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2)
  rw [← Risch.GC.K.checkPlace_toK]
  exact (checkFibre_spec (hsF.fibs fw hfw)).1 w hw

/-- The shape of `placesK`'s entries. -/
lemma mem_placesK (Fs : FactorSystem K) (fw : FibreW)
    (t : ℕ × Poly K × Poly K × Risch.GC.K.PlaceWK K Unit) (ht : t ∈ placesK Fs fw) :
    ∃ ia < fw.places.length, ∃ μk ∈ factorsK Fs (mapP (fw.places.getD ia default).μ),
      t = (ia, pickPi (factorsK Fs (mapP fw.π)) μk (mapP (fw.places.getD ia default).α), μk,
        bcW (fw.places.getD ia default) μk
          (pickPi (factorsK Fs (mapP fw.π)) μk (mapP (fw.places.getD ia default).α))) := by
  simp only [placesK, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨ia, hia, μk, hμk, rfl⟩ := ht
  exact ⟨ia, hia, μk, hμk, rfl⟩

/-- **The factor data at a checked ℚ witness:** `μₖ` monic irreducible dividing `μ`, its `πⱼ` a monic
irreducible factor of `π` with `πⱼ(α) ≡ 0 mod μₖ`. -/
lemma placeK_facts (Fs : FactorSystem K) (C : Curve) (π : PQ) (w : PlaceW)
    (hw : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C (powB C.n) π (Risch.GC.K.PlaceW.toK w) = true)
    (μk : Poly K) (hμk : μk ∈ factorsK Fs (mapP w.μ)) :
    μk.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly μk) ∧
      CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ) ∧
      pickPi (factorsK Fs (mapP π)) μk (mapP w.α) ∈ factorsK Fs (mapP π) ∧
      (pickPi (factorsK Fs (mapP π)) μk (mapP w.α)).leadingCoeff = 1 ∧
      Irreducible (CPolynomial.toPoly (pickPi (factorsK Fs (mapP π)) μk (mapP w.α))) ∧
      nred μk (sevalQ μk 1 (pickPi (factorsK Fs (mapP π)) μk (mapP w.α)) [mapP w.α]).head! = 0 := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := Risch.GC.K.irrQZ.sound _ _ pc.μIrr
  obtain ⟨hl, hirr⟩ := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc.μlc) μk hμk
  have hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP (K := K) w.μ) := by
    have h := fd_prod (K := K) Fs pc.μlc hμirr
    change CPolynomial.toPoly (mapP (K := K) w.μ) = _ at h
    rw [h]
    exact List.dvd_prod (List.mem_map_of_mem hμk)
  have hex := fd_root (K := K) Fs Risch.GC.K.irrQZ C (powB C.n) π _ hw μk hμk
  obtain ⟨hmem, hroot⟩ := pickPi_spec (factorsK Fs (mapP π)) μk (mapP w.α) (by
    obtain ⟨πj, hπj, hr⟩ := hex
    exact ⟨πj, hπj, (rootTest_iff _ _ _).2 hr⟩)
  obtain ⟨hπl, hπirr⟩ := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc.πlc) _ hmem
  exact ⟨hl, hirr, hdvd, hmem, hπl, hπirr, (rootTest_iff _ _ _).1 hroot⟩

/-- **The base-changed witness checks** (part A's `checkPlaceK_bcAt`). -/
lemma checkPlace_bcW (Fs : FactorSystem K) (S : IrrCertSystem K Unit) (C : Curve) (π : PQ) (w : PlaceW)
    (hw : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C (powB C.n) π (Risch.GC.K.PlaceW.toK w) = true)
    (μk : Poly K) (hμk : μk ∈ factorsK Fs (mapP w.μ)) :
    Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc (powB C.n))
      (pickPi (factorsK Fs (mapP π)) μk (mapP w.α))
      (bcW w μk (pickPi (factorsK Fs (mapP π)) μk (mapP w.α))) = true := by
  obtain ⟨hl, hirr, hdvd, -, hπl, hπirr, hroot⟩ := placeK_facts Fs C π w hw μk hμk
  rw [bcW_eq_bcAt S]
  exact checkPlaceK_bcAt Risch.GC.K.irrQZ S C (powB C.n) π _ hw μk _ hl hirr hdvd hπl hπirr hroot

end Places

end Risch.AlgC.M2
