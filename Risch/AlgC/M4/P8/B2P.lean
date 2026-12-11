import Risch.AlgC.M4.P8.LocalP
import Risch.AlgC.M2.B2

/-!
# ADR 0062 P8 (§2.29.2 step 2): the base-changed support's places and fibres (class P)

M2's `B2` (`b2_local_of`, `b2_local_w_of`, `b2_fibre_ok_of`) on class P: the Kummer inputs (`checkC01`, `superF`,
squarefree `T`) were used only for the basis facts and span over `K` and for M2's superelliptic place lemmas. Here the
basis facts and span are hypotheses (supplied on P by `BasesK`), and the place lemmas are `LocalP`'s.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 IsDedekindDomain

section Local

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- **The places over a witnessed ℚ-place, on P** (M2's `b2_local_of`): each base change names exactly one place,
over `P` with index `1`; every place over `P` is named by one; distinct factors name distinct places. -/
theorem b2_local_P (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') := by
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hchk : ∀ ν ∈ μs, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc B) (πj ν)
      (PlaceWK.bcAt S w ν (πj ν)) = true := fun ν hν =>
    checkPlaceK_bcAt S₀ S C B π w hw ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  have huniq : ∀ ν ∈ μs, ∀ {Q Q' : Ideal (Risch.GC.K.OC (C.baseChange K))},
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q →
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q' → Q = Q' :=
    fun ν hν _ _ h1 h2 => Risch.G5.K.placeIs_eq_of_check_of hmaxK hspK (hchk ν hν) h1 h2
  have hex : ∀ ν ∈ μs, ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 := fun ν hν =>
    lb_exists_place_bc S₀ S C B mc hmaxK π w hw P hP ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν)
  refine ⟨fun ν hν => ?_, fun Q' e hlo => ?_, fun ν hν ν' hν' Q' h1 h2 => ?_⟩
  · obtain ⟨Q, hQ, hlo⟩ := hex ν hν
    exact ⟨Q, hlo, fun Q' => ⟨fun h' => huniq ν hν h' hQ, fun e => e ▸ hQ⟩⟩
  · have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨Q'⟩
    choose! Qf hQf using hex
    obtain ⟨μk, hm, rfl⟩ := place_complete_P hK S₀ S C hsm hsmK B mc hmax hmaxK π w hw P hP μs hprod πj hμk
      hμkirr hπj hπjirr hroot Qf (fun ν hν => (hQf ν hν).1) Q' hlo
    exact ⟨μk, hm, (hQf μk hm).1⟩
  · obtain ⟨Q0, -⟩ := hex ν hν
    have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨Q0⟩
    choose! Qf hQf using hex
    by_contra hne
    apply place_distinct_P hK S₀ S C hsm hsmK B mc hmax hmaxK π w hw P hP μs hprod hcop πj hμk hμkirr hπj
      hπjirr hroot Qf (fun ν hν => (hQf ν hν).1) hν hν' hne
    apply HeightOneSpectrum.ext
    exact (huniq ν hν (hQf ν hν).1 h1).trans (huniq ν' hν' h2 (hQf ν' hν').1)

/-- `b2_local_P` with the factors of a factorization system (M2's `b2_local_w_of`). -/
theorem b2_local_w_P (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') := by
  have pc := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S₀.sound _ _ pc.μIrr
  have hne := b2_mapP_ne_zero (K := K) pc.μlc
  have hneπ := b2_mapP_ne_zero (K := K) pc.πlc
  exact b2_local_P hK S₀ S C hsm hsmK B mc hmax hmaxK hspK π w hw P hP _
    (b2_facs_prod Fs hne (b2_lc_mapP pc.μlc) (b2_sqfree_mapP hμirr))
    (fun a ha b hb hab => b2_coprime_of_ne (b2_facs_lc Fs hne ha) (b2_facs_lc Fs hne hb)
      (b2_facs_irr Fs hne ha) (b2_facs_irr Fs hne hb) hab) _
    (fun μk hm => b2_facs_lc Fs hne hm) (fun μk hm => b2_facs_irr Fs hne hm)
    (fun μk hm => b2_facs_lc Fs hneπ (b2_piOf_facts Fs hw hm).1)
    (fun μk hm => b2_facs_irr Fs hneπ (b2_piOf_facts Fs hw hm).1)
    (fun μk hm => (b2_piOf_facts Fs hw hm).2)

/-- **The finite fibres on P** (M2's `b2_fibre_ok_of`): each `K`-factor `πj` of a ℚ fibre's `π` gives a checked
`K`-fibre. -/
theorem b2_fibre_ok_P (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  obtain ⟨hπlc, hπirr⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero (K := K) hπlc
  have hpl := (Risch.GC.K.checkFibre_spec hfw).1
  set ws := (b2_H S Fs (fw, ms) πj).map Prod.fst with hws_def
  -- every listed `K`-witness is checked
  have hws : ∀ x ∈ ws, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc B) πj x = true := by
    intro x hx
    obtain ⟨w, hw, μk, hμk, hpi, rfl⟩ := b2_mem_ws S Fs hx
    have hwc := hpl w hw
    have pc := Risch.GC.K.placeCheck_of hwc
    have hne := b2_mapP_ne_zero (K := K) pc.μlc
    have hf2 := b2_piOf_facts Fs hwc hμk
    rw [hpi] at hf2
    exact checkPlaceK_bcAt S₀ S C B fw.π w hwc μk πj (b2_facs_lc Fs hne hμk)
      (b2_facs_irr Fs hne hμk) (b2_facs_dvd Fs hne hμk) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hπj) hf2.2
  have huniqK : ∀ x ∈ ws, ∀ Q Q', Risch.GC.K.PlaceIs (C.baseChange K) x Q →
      Risch.GC.K.PlaceIs (C.baseChange K) x Q' → Q = Q' := fun x hx Q Q' h1 h2 =>
    Risch.G5.K.placeIs_eq_of_check_of hBK hspK (hws x hx) h1 h2
  -- the ℚ place of each listed witness
  have hPw : ∀ i : Fin fw.places.length, ∃ P : HeightOneSpectrum (OC C),
      Risch.GC.K.PlaceIs C (fw.places.get i) P.asIdeal ∧
      ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C (fw.places.get i) P'.asIdeal ↔ P' = P := by
    intro i
    obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 fw hfw i
    exact ⟨v, (huniq v).2 rfl, huniq⟩
  -- the names are distinct
  have hnodup : (ws.map (b2_name (C.baseChange K))).Nodup := by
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
      obtain ⟨ha, -, hc⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK fw.π p.1 hwc P hP
      have hne := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hwc).μlc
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
      obtain ⟨hai, -, -⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK fw.π _ hwi Pi hPi
      obtain ⟨haj, -, -⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK fw.π _ hwj Pj hPj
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
  have hvπj : algebraMap (Polynomial K) (Risch.GC.K.OC (C.baseChange K)) (CPolynomial.toPoly πj) ∈
      v.asIdeal := by
    have : CPolynomial.toPoly πj ∈ v.asIdeal.under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
    exact this
  obtain ⟨P, e, he, hmem, hval⟩ := exists_under hK C (C.baseChange K) (bcMap K C)
    (bcMap_algebraMap K C) v
  have hloQ : LiesOver C K (.inl v) (.inl P) e := ⟨he, hval⟩
  -- `π ∈ P`
  have hπP : algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly fw.π) ∈ P.asIdeal := by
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
  obtain ⟨-, hb, -⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK fw.π _ hwc P hPi
  obtain ⟨μk, hμk, hvμ⟩ := hb v e hloQ
  have hpieq : b2_piOf Fs fw.π (fw.places.get i).α μk = πj := by
    by_contra hne
    have hf2 := b2_piOf_facts Fs hwc hμk
    have hne0 := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hwc).μlc
    obtain ⟨a, b, hab⟩ := b2_coprime_of_ne (b2_facs_lc Fs hneπ hf2.1) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hf2.1) (b2_facs_irr Fs hneπ hπj) hne
    have hchk := checkPlaceK_bcAt S₀ S C B fw.π _ hwc μk _ (b2_facs_lc Fs hne0 hμk)
      (b2_facs_irr Fs hne0 hμk) (b2_facs_dvd Fs hne0 hμk) (b2_facs_lc Fs hneπ hf2.1)
      (b2_facs_irr Fs hneπ hf2.1) hf2.2
    have h1 := Risch.GC.K.pi_mem_of_placeIs hchk hvμ
    have h2 : (1 : Risch.GC.K.OC (C.baseChange K)) ∈ v.asIdeal := by
      have := congrArg (algebraMap (Polynomial K) (Risch.GC.K.OC (C.baseChange K))) hab
      rw [map_add, map_mul, map_mul, map_one] at this
      rw [← this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ hvπj)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  rw [hpieq] at hvμ
  -- the `K`-witness is listed
  have hi' : (i : ℕ) < (fw.places.zip ms).length := by rw [List.length_zip]; omega
  have hmemx : PlaceWK.bcAt S (fw.places.get i) μk πj ∈ ws := by
    rw [hws_def]
    refine List.mem_map.2 ⟨(PlaceWK.bcAt S (fw.places.get i) μk πj, ms[(i : ℕ)]'(by omega)), ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨(fw.places.zip ms)[(i : ℕ)], List.getElem_mem hi', ?_⟩
    rw [List.getElem_zip]
    refine List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, ?_⟩, rfl⟩
    rw [decide_eq_true_eq]; exact hpieq
  obtain ⟨i0, hi0, hxi0⟩ := List.getElem_of_mem hmemx
  have hname : ∀ (k : ℕ) (hk : k < ws.length),
      Risch.GC.K.PlaceIs (C.baseChange K) ws[k] v.asIdeal → (ws.map (b2_name (C.baseChange K)))[k]'(by
        rw [List.length_map]; exact hk) = v.asIdeal := by
    intro k hk hP
    rw [List.getElem_map]
    exact b2_name_eq (huniqK _ (List.getElem_mem hk)) hP
  refine ⟨⟨i0, hi0⟩, by simpa [hxi0] using hvμ, fun k hk => ?_⟩
  have e1 := hname k k.2 (by simpa using hk)
  have e2 := hname i0 hi0 (by rw [hxi0]; exact hvμ)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 (e1.trans e2.symm))

end Local

end Risch.AlgC.M4.P8
