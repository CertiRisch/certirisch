import Risch.GK.BC.SepP
import Risch.GK.BC.Under
set_option autoImplicit false
open Polynomial CompPoly Risch.GC Risch.AlgC
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
open IsDedekindDomain
namespace Risch.GK.BC
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
/-- C6a-3-D1 `CompleteBC` along `φ` (ℚ's `Risch.GC.C6a.CompleteBC` is its instance at `Rat.castHom K`). -/
def CompleteBC (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (C : Curve K₀) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (CM.mapC φ C).toPolyK)] (B : OrderBasis K₀) : Prop :=
  ∀ (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.K.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly ((CM.pm φ) w.μ) = (μs.map CPolynomial.toPoly).prod →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [(CM.pm φ) w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) (e : ℕ),
      LiesOver C φ (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk

/-- C6a-3-D2 `DistinctBC` along `φ` (ℚ's `Risch.GC.C6a.DistinctBC` at `Rat.castHom K`). -/
def DistinctBC (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (C : Curve K₀) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (CM.mapC φ C).toPolyK)] (B : OrderBasis K₀) : Prop :=
  ∀ (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.K.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly ((CM.pm φ) w.μ) = (μs.map CPolynomial.toPoly).prod →
      (∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [(CM.pm φ) w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ {μk μk' : Poly K}, μk ∈ μs → μk' ∈ μs → μk ≠ μk' → Q μk ≠ Q μk'

/-! ## (c) P8's `b2` lemmas with the local facts as hypotheses (D-C6a34-1) -/

theorem b2_local_gen (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (B : OrderBasis K₀) (mc : MaxCert K₀) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hc : CompleteBC φ S₀ S C B) (hd : DistinctBC φ S₀ S C B)
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly ((CM.pm φ) w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [(CM.pm φ) w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)),
        LiesOver C φ (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (CM.mapC φ C)),
          Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) (e : ℕ),
        LiesOver C φ (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (CM.mapC φ C)),
        Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk' (πj μk')) Q' → μk = μk') := by
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly ((CM.pm φ) w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hchk : ∀ ν ∈ μs, Risch.GC.K.checkPlaceK S (CM.mapC φ C) ((CM.mapB φ) B) (πj ν)
      ((PlaceWK.bcAt φ) S w ν (πj ν)) = true := fun ν hν =>
    checkPlaceK_bcAt φ S₀ S C B π w hw ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  have huniq : ∀ ν ∈ μs, ∀ {Q Q' : Ideal (Risch.GC.K.OC (CM.mapC φ C))},
      Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w ν (πj ν)) Q →
      Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w ν (πj ν)) Q' → Q = Q' :=
    fun ν hν _ _ h1 h2 => Risch.G5.K.placeIs_eq_of_check_of hmaxK hspK (hchk ν hν) h1 h2
  have hex : ∀ ν ∈ μs, ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)),
      Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w ν (πj ν)) Q.asIdeal ∧
      LiesOver C φ (.inl Q) (.inl P) 1 := fun ν hν =>
    lb_exists_place_bc φ S₀ S C B mc hmaxK π w hw P hP ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  refine ⟨fun ν hν => ?_, fun Q' e hlo => ?_, fun ν hν ν' hν' Q' h1 h2 => ?_⟩
  · obtain ⟨Q, hQ, hlo⟩ := hex ν hν
    exact ⟨Q, hlo, fun Q' => ⟨fun h' => huniq ν hν h' hQ, fun e => e ▸ hQ⟩⟩
  · have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) := ⟨Q'⟩
    choose! Qf hQf using hex
    obtain ⟨μk, hm, rfl⟩ := hc π w hw P hP μs hprod πj hμk hμkirr hπj hπjirr hroot Qf
      (fun ν hν => (hQf ν hν).1) Q' e hlo
    exact ⟨μk, hm, (hQf μk hm).1⟩
  · obtain ⟨Q0, -⟩ := hex ν hν
    have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) := ⟨Q0⟩
    choose! Qf hQf using hex
    by_contra hne
    apply hd π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot Qf (fun ν hν => (hQf ν hν).1) hν hν' hne
    apply HeightOneSpectrum.ext
    exact (huniq ν hν (hQf ν hν).1 h1).trans (huniq ν' hν' h2 (hQf ν' hν').1)

theorem b2_local_w_gen (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (B : OrderBasis K₀) (mc : MaxCert K₀) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hc : CompleteBC φ S₀ S C B) (hd : DistinctBC φ S₀ S C B)
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs ((CM.pm φ) w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)),
        LiesOver C φ (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (CM.mapC φ C)),
          Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (b2_piOf φ Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) (e : ℕ),
        LiesOver C φ (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs ((CM.pm φ) w.μ), Risch.GC.K.PlaceIs (CM.mapC φ C)
          ((PlaceWK.bcAt φ) S w μk (b2_piOf φ Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs ((CM.pm φ) w.μ), ∀ μk' ∈ b2_facs Fs ((CM.pm φ) w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (CM.mapC φ C)),
        Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk (b2_piOf φ Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w μk' (b2_piOf φ Fs π w.α μk')) Q' →
          μk = μk') := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S₀.sound _ _ pc.μIrr
  have hne := b2_mapP_ne_zero φ pc.μlc
  have hneπ := b2_mapP_ne_zero φ pc.πlc
  exact b2_local_gen φ hK S₀ S C B mc hmax hmaxK hc hd hspK π w hw P hP _
    (b2_facs_prod Fs hne (b2_lc_mapP φ pc.μlc) (b2_sqfree_mapP φ hμirr))
    (fun a ha b hb hab => b2_coprime_of_ne (b2_facs_lc Fs hne ha) (b2_facs_lc Fs hne hb)
      (b2_facs_irr Fs hne ha) (b2_facs_irr Fs hne hb) hab) _
    (fun μk hm => b2_facs_lc Fs hne hm) (fun μk hm => b2_facs_irr Fs hne hm)
    (fun μk hm => b2_facs_lc Fs hneπ (b2_piOf_facts φ Fs hw hm).1)
    (fun μk hm => b2_facs_irr Fs hneπ (b2_piOf_facts φ Fs hw hm).1)
    (fun μk hm => (b2_piOf_facts φ Fs hw hm).2)

theorem b2_fibre_ok_gen (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis K₀) (mc : MaxCert K₀) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hc : CompleteBC φ S₀ S C B) (hd : DistinctBC φ S₀ S C B)
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    (fw : Risch.GC.K.FibreWK K₀ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs ((CM.pm φ) fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (CM.mapC φ C) ((CM.mapB φ) B)
      ⟨πj, (b2_H φ S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  obtain ⟨hπlc, hπirr⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero φ hπlc
  have hpl := (Risch.GC.K.checkFibre_spec hfw).1
  set ws := (b2_H φ S Fs (fw, ms) πj).map Prod.fst with hws_def
  -- every listed `K`-witness is checked
  have hws : ∀ x ∈ ws, Risch.GC.K.checkPlaceK S (CM.mapC φ C) ((CM.mapB φ) B) πj x = true := by
    intro x hx
    obtain ⟨w, hw, μk, hμk, hpi, rfl⟩ := b2_mem_ws φ S Fs hx
    have hwc := hpl w hw
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero φ pc.μlc
    have hf2 := b2_piOf_facts φ Fs hwc hμk
    rw [hpi] at hf2
    exact checkPlaceK_bcAt φ S₀ S C B fw.π w hwc μk πj (b2_facs_lc Fs hne hμk)
      (b2_facs_irr Fs hne hμk) (b2_facs_dvd Fs hne hμk) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hπj) hf2.2
  have huniqK : ∀ x ∈ ws, ∀ Q Q', Risch.GC.K.PlaceIs (CM.mapC φ C) x Q →
      Risch.GC.K.PlaceIs (CM.mapC φ C) x Q' → Q = Q' := fun x hx Q Q' h1 h2 =>
    Risch.G5.K.placeIs_eq_of_check_of hBK hspK (hws x hx) h1 h2
  -- the ℚ place of each listed witness
  have hPw : ∀ i : Fin fw.places.length, ∃ P : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.PlaceIs C (fw.places.get i) P.asIdeal ∧
      ∀ P' : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (fw.places.get i) P'.asIdeal ↔ P' = P := by
    intro i
    obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 fw hfw i
    exact ⟨v, (huniq v).2 rfl, huniq⟩
  -- the names are distinct
  have hnodup : (ws.map (b2_name (CM.mapC φ C))).Nodup := by
    rw [hws_def, List.map_map]
    simp only [b2_H, List.map_flatMap, List.map_map]
    rw [List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
      have hi' : i < fw.places.length := by rw [List.length_zip] at hi; omega
      have hpe : p.1 = fw.places.get ⟨i, hi'⟩ := by rw [← hpi, List.getElem_zip]; rfl
      obtain ⟨P, hP, -⟩ := hPw ⟨i, hi'⟩
      rw [← hpe] at hP
      have hwc := hpl p.1 (List.of_mem_zip hp).1
      obtain ⟨ha, -, hc⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK fw.π p.1 hwc P hP
      have hne := b2_mapP_ne_zero φ (Risch.GC.K.placeCheck_of hwc).μlc
      refine List.Nodup.map_on (fun μk hμk μk' hμk' heq => ?_) ((b2_facs_nodup Fs hne).filter _)
      obtain ⟨hm, hp1⟩ := List.mem_filter.1 hμk
      obtain ⟨hm', hp2⟩ := List.mem_filter.1 hμk'
      rw [decide_eq_true_eq] at hp1 hp2
      simp only [Function.comp_apply] at heq
      obtain ⟨Q1, -, hQ1⟩ := ha μk hm
      obtain ⟨Q2, -, hQ2⟩ := ha μk' hm'
      rw [hp1] at hQ1
      rw [hp2] at hQ2
      have e1 := b2_name_eq (fun Q Q' h1 h2 => (hQ1 Q).1 h1 ▸ ((hQ1 Q').1 h2).symm ▸ rfl)
        ((hQ1 _).2 rfl)
      have e2 := b2_name_eq (fun Q Q' h1 h2 => (hQ2 Q).1 h1 ▸ ((hQ2 Q').1 h2).symm ▸ rfl)
        ((hQ2 _).2 rfl)
      rw [e1, e2] at heq
      refine hc μk hm μk' hm' Q1.asIdeal ?_ ?_
      · rw [hp1]; exact (hQ1 _).2 rfl
      · rw [hp2, heq]; exact (hQ2 _).2 rfl
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij a ha hb
      have hi' : i < fw.places.length := by rw [List.length_zip] at hi; omega
      have hj' : j < fw.places.length := by rw [List.length_zip] at hj; omega
      have hpi : ((fw.places.zip ms)[i]).1 = fw.places.get ⟨i, hi'⟩ := by rw [List.getElem_zip]; rfl
      have hpj : ((fw.places.zip ms)[j]).1 = fw.places.get ⟨j, hj'⟩ := by rw [List.getElem_zip]; rfl
      obtain ⟨Pi, hPi, -⟩ := hPw ⟨i, hi'⟩
      obtain ⟨Pj, hPj, -⟩ := hPw ⟨j, hj'⟩
      have hwi := hpl _ (List.get_mem fw.places ⟨i, hi'⟩)
      have hwj := hpl _ (List.get_mem fw.places ⟨j, hj'⟩)
      obtain ⟨hai, -, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK fw.π _ hwi Pi hPi
      obtain ⟨haj, -, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK fw.π _ hwj Pj hPj
      obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨μk', hμk', heq⟩ := List.mem_map.1 hb
      simp only [Function.comp_apply, hpi, hpj] at heq hμk hμk'
      obtain ⟨hm, hp1⟩ := List.mem_filter.1 hμk
      obtain ⟨hm', hp2⟩ := List.mem_filter.1 hμk'
      rw [decide_eq_true_eq] at hp1 hp2
      obtain ⟨Q1, hl1, hQ1⟩ := hai μk hm
      obtain ⟨Q2, hl2, hQ2⟩ := haj μk' hm'
      rw [hp1] at hQ1
      rw [hp2] at hQ2
      have e1 := b2_name_eq (fun Q Q' h1 h2 => (hQ1 Q).1 h1 ▸ ((hQ1 Q').1 h2).symm ▸ rfl)
        ((hQ1 _).2 rfl)
      have e2 := b2_name_eq (fun Q Q' h1 h2 => (hQ2 Q).1 h1 ▸ ((hQ2 Q').1 h2).symm ▸ rfl)
        ((hQ2 _).2 rfl)
      rw [e1, e2] at heq
      have hQQ : Q1 = Q2 := HeightOneSpectrum.ext heq.symm
      subst hQQ
      obtain ⟨hPP, -⟩ := liesOver_unique hl1 hl2
      have hPP' : Pi = Pj := Sum.inl_injective hPP
      subst hPP'
      exact Risch.GC.K.placeIs_inj hB0 fw hfw (i := ⟨i, hi'⟩) (i' := ⟨j, hj'⟩)
        (fun e => by simp [Fin.ext_iff] at e; omega) hPi hPj
  refine Risch.G5.K.exists_fibreW_of' hBK hspK πj (Risch.GC.K.monic_of_lc (b2_facs_lc Fs hneπ hπj))
    (b2_facs_irr Fs hneπ hπj) ws hws fun v hlo => ?_
  have hvπj : algebraMap (Polynomial K) (Risch.GC.K.OC (CM.mapC φ C)) (CPolynomial.toPoly πj) ∈
      v.asIdeal := by
    have : CPolynomial.toPoly πj ∈ v.asIdeal.under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
    exact this
  obtain ⟨P, e, he, hmem, hval⟩ := exists_under φ hK C (CM.mapC φ C) (bcMap φ C)
    (bcMap_algebraMap φ C) v
  have hloQ : LiesOver C φ (.inl v) (.inl P) e := ⟨he, hval⟩
  -- `π ∈ P`
  have hπP : algebraMap (Polynomial K₀) (Risch.GC.K.OC C) (CPolynomial.toPoly fw.π) ∈ P.asIdeal := by
    rw [hmem, b2_bcMap_poly, HeightOneSpectrum.valuation_lt_one_iff_mem, ← ebc_toPoly_mapP]
    obtain ⟨c, hc⟩ := b2_facs_dvd Fs hneπ hπj
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ hvπj
  have hloP : P.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    have := P.isPrime
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hπirr).eq_of_le
      (Ideal.comap_ne_top _ P.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hπP
  obtain ⟨Pf, -, hPf, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis B mc hB0 fw hfw
  obtain ⟨i, hi⟩ := hcomp P.asIdeal P.isPrime hloP
  have hPi : Risch.GC.K.PlaceIs C (fw.places.get i) P.asIdeal := by
    obtain ⟨ε, hε, hv⟩ := hPf i
    exact ⟨ε, hε, hi ▸ hv⟩
  have hwc := hpl _ (List.get_mem fw.places i)
  obtain ⟨-, hb, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK fw.π _ hwc P hPi
  obtain ⟨μk, hμk, hvμ⟩ := hb v e hloQ
  have hpieq : b2_piOf φ Fs fw.π (fw.places.get i).α μk = πj := by
    by_contra hne
    have hf2 := b2_piOf_facts φ Fs hwc hμk
    have hne0 := b2_mapP_ne_zero φ (Risch.GC.K.placeCheck_of hwc).μlc
    obtain ⟨a, b, hab⟩ := b2_coprime_of_ne (b2_facs_lc Fs hneπ hf2.1) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hf2.1) (b2_facs_irr Fs hneπ hπj) hne
    have hchk := checkPlaceK_bcAt φ S₀ S C B fw.π _ hwc μk _ (b2_facs_lc Fs hne0 hμk)
      (b2_facs_irr Fs hne0 hμk) (b2_facs_dvd Fs hne0 hμk) (b2_facs_lc Fs hneπ hf2.1)
      (b2_facs_irr Fs hneπ hf2.1) hf2.2
    have h1 := Risch.GC.K.pi_mem_of_placeIs hchk hvμ
    have h2 : (1 : Risch.GC.K.OC (CM.mapC φ C)) ∈ v.asIdeal := by
      have := congrArg (algebraMap (Polynomial K) (Risch.GC.K.OC (CM.mapC φ C))) hab
      rw [map_add, map_mul, map_mul, map_one] at this
      rw [← this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ hvπj)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  rw [hpieq] at hvμ
  -- the `K`-witness is listed
  have hi' : (i : ℕ) < (fw.places.zip ms).length := by rw [List.length_zip]; omega
  have hmemx : (PlaceWK.bcAt φ) S (fw.places.get i) μk πj ∈ ws := by
    rw [hws_def]
    refine List.mem_map.2 ⟨((PlaceWK.bcAt φ) S (fw.places.get i) μk πj, ms[(i : ℕ)]'(by omega)), ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨(fw.places.zip ms)[(i : ℕ)], List.getElem_mem hi', ?_⟩
    rw [List.getElem_zip]
    refine List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, ?_⟩, rfl⟩
    rw [decide_eq_true_eq]; exact hpieq
  obtain ⟨i0, hi0, hxi0⟩ := List.getElem_of_mem hmemx
  have hname : ∀ (k : ℕ) (hk : k < ws.length),
      Risch.GC.K.PlaceIs (CM.mapC φ C) ws[k] v.asIdeal → (ws.map (b2_name (CM.mapC φ C)))[k]'(by
        rw [List.length_map]; exact hk) = v.asIdeal := by
    intro k hk hP
    rw [List.getElem_map]
    exact b2_name_eq (huniqK _ (List.getElem_mem hk)) hP
  refine ⟨⟨i0, hi0⟩, by simpa [hxi0] using hvμ, fun k hk => ?_⟩
  have e1 := hname k k.2 (by simpa using hk)
  have e2 := hname i0 hi0 (by rw [hxi0]; exact hvμ)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 (e1.trans e2.symm))

open Risch.G5 Risch.GCInt Risch.AlgC.M1 in
theorem sepFK_fibre_ok_gen (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve K₀) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis K₀) (mc : MaxCert K₀) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hc : CompleteBC φ S₀ S C B) (hd : DistinctBC φ S₀ S C B)
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs ((CM.pm φ) z.1.π)) :
    Risch.GC.K.checkFibreK S (CM.mapC φ C) ((CM.mapB φ) B)
      ⟨πj, (b2_H φ S Fs z πj).map Prod.fst, sepFK φ Fs C.n ((CM.mapMC φ) mc) z πj⟩ = true := by
  obtain ⟨hπlc, -⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero φ hπlc
  obtain ⟨sep', h'⟩ := b2_fibre_ok_gen φ hK S₀ S Fs C hn B mc hB0 hBK hc hd hspK z.1 z.2 hlen hfw πj hπj
  have hplQ := (Risch.GC.K.checkFibre_spec hfw).1
  have hspecQ := Risch.GC.K.checkFibre_spec hfw
  set pl := plK φ Fs z πj with hpl_def
  set ws := (b2_H φ S Fs z πj).map Prod.fst with hws_def
  have hwsE : ws = pl.map fun a => (PlaceWK.bcAt φ) S (z.1.places.getD a.1 default) a.2 πj := plK_ws φ S Fs z πj
  have hwl : ws.length = pl.length := by rw [hwsE, List.length_map]
  have hwget : ∀ k < pl.length, ws.getD k default =
      (PlaceWK.bcAt φ) S (z.1.places.getD (pl.getD k (0, 0)).1 default) (pl.getD k (0, 0)).2 πj := by
    intro k hk
    rw [hwsE, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
  have hchk : ∀ k < pl.length, Risch.GC.K.checkPlaceK S (CM.mapC φ C) ((CM.mapB φ) B) πj
      (ws.getD k default) = true := fun k hk =>
    (Risch.GC.K.checkFibre_spec h').1 _ (getD_mem_of_lt' (show k < ws.length by omega))
  refine Risch.G5.K.checkFibreK_resep hBK hspK (b2_facs_irr Fs hneπ hπj) h' _ ?_
    fun k hk Qi Qj hi hj => ?_
  · simp only [sepFK, List.length_map, ← hpl_def, hwl]
  have hfp : Risch.GC.K.fibrePairs ws.length = Risch.GC.K.fibrePairs pl.length := by rw [hwl]
  have hk' : k < (Risch.GC.K.fibrePairs pl.length).length := by rw [← hfp]; exact hk
  have hab_eq : (Risch.GC.K.fibrePairs ws.length)[k] = (Risch.GC.K.fibrePairs pl.length)[k] :=
    List.getElem_of_eq hfp _
  rw [hab_eq] at hi hj
  obtain ⟨hij, hjl⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk')
  set i := ((Risch.GC.K.fibrePairs pl.length)[k]).1 with hi_def
  set j := ((Risch.GC.K.fibrePairs pl.length)[k]).2 with hj_def
  have hsk : (sepFK φ Fs C.n ((CM.mapMC φ) mc) z πj).getD k [] =
      (if (pl.getD i (0, 0)).1 = (pl.getD j (0, 0)).1 then
        polyAtCoords C.n ((CM.mapMC φ) mc) (pl.getD i (0, 0)).2
          ((z.1.places.getD (pl.getD i (0, 0)).1 default).resgen.map (CM.pm φ))
      else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf
        ((pl.getD i (0, 0)).1, (pl.getD j (0, 0)).1)) []).map (CM.pm φ)) := by
    unfold sepFK
    rw [List.getD_eq_getElem _ _ (by simpa [← hpl_def] using hk'), List.getElem_map]
  rw [hsk]
  have hxi := hchk i (by omega)
  have hxj := hchk j hjl
  rw [hwget i (by omega)] at hi hxi
  rw [hwget j hjl] at hj hxj
  set A := pl.getD i (0, 0) with hA_def
  set Bq := pl.getD j (0, 0) with hB_def
  by_cases hAB : A.1 = Bq.1
  · rw [if_pos hAB]
    refine ⟨(polyAt_mem_iff hBK hxi hi A.2).2 (AdjoinRoot.mk_self), fun hm => ?_⟩
    rw [show z.1.places.getD Bq.1 default = z.1.places.getD A.1 default by rw [hAB]] at hj hxj
    have h1 := (polyAt_mem_iff hBK hxj hj A.2).1 hm
    have pca := Risch.GC.K.placeCheck_of hxi
    have pcb := Risch.GC.K.placeCheck_of hxj
    have hdvd := AdjoinRoot.mk_eq_zero.1 h1
    have hirrA : Irreducible (CPolynomial.toPoly A.2) := S.sound _ _ pca.μIrr
    have hirrB : Irreducible (CPolynomial.toPoly Bq.2) := S.sound _ _ pcb.μIrr
    have heq : A.2 = Bq.2 := CPolynomial.toPoly_injective (Polynomial.eq_of_monic_of_associated
      (Risch.GC.K.monic_of_lc pca.μlc) (Risch.GC.K.monic_of_lc pcb.μlc)
      (hirrB.associated_of_dvd hirrA hdvd).symm)
    have hgi : ws.get ⟨i, by omega⟩ = (PlaceWK.bcAt φ) S (z.1.places.getD A.1 default) A.2 πj := by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ default, hwget i (by omega)]
    have hgj : ws.get ⟨j, by omega⟩ = (PlaceWK.bcAt φ) S (z.1.places.getD A.1 default) A.2 πj := by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ default, hwget j hjl, ← hAB, ← heq]
    exact Risch.GC.K.placeIs_inj hBK ⟨πj, ws, sep'⟩ h' (i := ⟨i, show i < ws.length by omega⟩)
      (i' := ⟨j, show j < ws.length by omega⟩)
      (fun e => by simp [Fin.ext_iff] at e; omega) (hgi ▸ hi) (hgj ▸ hi)
  · rw [if_neg hAB]
    have hle : A.1 ≤ Bq.1 := by
      have hs := plK_sorted φ Fs z πj
      rw [← hpl_def] at hs
      have := List.pairwise_iff_getElem.1 hs i j
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hij
      rw [hA_def, hB_def, List.getD_eq_getElem _ _ (show i < pl.length by omega),
        List.getD_eq_getElem _ _ hjl]
      simpa using this
    have hlt : A.1 < Bq.1 := lt_of_le_of_ne hle hAB
    obtain ⟨hA1, hA2, hA3⟩ := mem_plK φ (getD_mem_of_lt' (d := (0, 0)) (show i < pl.length by omega))
    obtain ⟨hB1, hB2, hB3⟩ := mem_plK φ (getD_mem_of_lt' (d := (0, 0)) hjl)
    rw [← hA_def] at hA1 hA2 hA3
    rw [← hB_def] at hB1 hB2 hB3
    have hgA : z.1.places.getD A.1 default = z.1.places.get ⟨A.1, hA1⟩ := by
      rw [List.getD_eq_getElem _ _ hA1]; rfl
    have hgB : z.1.places.getD Bq.1 default = z.1.places.get ⟨Bq.1, hB1⟩ := by
      rw [List.getD_eq_getElem _ _ hB1]; rfl
    obtain ⟨vA, -, -, -, huA, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 z.1 hfw ⟨A.1, hA1⟩
    obtain ⟨vB, -, -, -, huB, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 z.1 hfw ⟨Bq.1, hB1⟩
    have hPA : Risch.GC.K.PlaceIs C (z.1.places.getD A.1 default) vA.asIdeal := hgA ▸ (huA vA).2 rfl
    have hPB : Risch.GC.K.PlaceIs C (z.1.places.getD Bq.1 default) vB.asIdeal := hgB ▸ (huB vB).2 rfl
    have hwA := hplQ _ (getD_mem_of_lt' (d := default) hA1)
    have hwB := hplQ _ (getD_mem_of_lt' (d := default) hB1)
    obtain ⟨haA, -, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK z.1.π _ hwA vA hPA
    obtain ⟨haB, -, -⟩ := b2_local_w_gen φ hK S₀ S Fs C B mc hB0 hBK hc hd hspK z.1.π _ hwB vB hPB
    obtain ⟨QA, hloA, hQA⟩ := haA A.2 hA2
    obtain ⟨QB, hloB, hQB⟩ := haB Bq.2 hB2
    rw [hA3] at hQA
    rw [hB3] at hQB
    rw [(hQA Qi).1 hi, (hQB Qj).1 hj]
    set u := z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) [] with hu
    rw [mapSep_mem_iff φ C hB0 hBK hloA u, mapSep_mem_iff φ C hB0 hBK hloB u]
    -- the ℚ fibre's reading of its separator for the pair `(A.1, Bq.1)`
    have hmem := mem_fibrePairs_of' hlt hB1
    have hidx := List.idxOf_lt_length_of_mem hmem
    set idx := (Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1) with hidx_def
    have hsl := hspecQ.2.2.1
    have hidx' : idx < z.1.sep.length := by omega
    have hx : ((A.1, Bq.1), u) ∈ (Risch.GC.K.fibrePairs z.1.places.length).zip z.1.sep := by
      have := List.getElem_mem (l := (Risch.GC.K.fibrePairs z.1.places.length).zip z.1.sep)
        (n := idx) (by rw [List.length_zip]; omega)
      rw [List.getElem_zip, List.getElem_idxOf] at this
      rw [hu, List.getD_eq_getElem _ _ hidx']
      exact this
    obtain ⟨⟨⟨-, r1⟩, -⟩, r2⟩ := hspecQ.2.2.2 _ hx
    refine ⟨(Risch.G5.K.mem_iff_reading_of hB0 hwA hPA u).2 r1, fun hm => ?_⟩
    have := (Risch.G5.K.mem_iff_reading_of hB0 hwB hPB u).1 hm
    simp only at r2
    omega

end Risch.GK.BC
