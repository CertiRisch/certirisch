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

end Local

end Risch.AlgC.M4.P8
