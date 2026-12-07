import Risch.AlgC.M2.CheckBC
import Risch.AlgC.M2.ExpBC
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.Points
import Risch.AlgC.M2.PointsW
import Risch.GC.K.Ideal

/-!
# ADR 0058 part A, S3: the base change at one witnessed place (for bridges B2, B3)

For a ℚ place `P` named by a checked witness `w`, and the monic `K`-irreducible factors `μs` of `μ`
(each with a `K`-factor `πj` of `π` vanishing at `α` mod it):
* `lb_exists_place_bc`: each base-changed witness `PlaceWK.bcAt S w μk πj` names a place `Q` of the base
  change with `LiesOver Q P 1` (the expansion of `ExpBC`, the place `placeW`);
* `lb_place_complete`: every place of the base change over `P` is one of these (a point over it lies over
  `P`, so is `(α(θ), Y₀(θ))` for a root `θ` of `μ`, hence of some `μk`, hence over `Q μk`;
  `pt_place_unique`);
* `lb_place_distinct`: distinct (coprime) factors give distinct places (`lb_pt_root_injective`).
`_powB` versions on M1's closed-form bases.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]

/-- **(ii)** The place of a base-changed witness lies over `P` with index 1. -/
theorem lb_exists_place_bc (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μk πj : Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CPolynomial.toPoly πj))
    (hroot : nred μk (sevalQ μk 1 πj [mapP w.α]).head! = 0) :
    ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk πj) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 := by
  have pc0 := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S₀.sound _ _ pc0.μIrr⟩
  have : Fact (Irreducible (CPolynomial.toPoly μk)) := ⟨hμkirr⟩
  obtain ⟨ε, hε, hPv⟩ := hP
  have hc : AdjoinRoot.mk (CPolynomial.toPoly μk) (CPolynomial.toPoly (mapP w.c)) ≠ 0 :=
    ebc_hc_of hdvd (Risch.GC.K.ev_c_ne (Risch.GC.K.monic_of_lc pc0.μlc) pc0.c_unit)
  obtain ⟨εK, hmap, hεK⟩ := ebc_exists_expansion C S πj hdvd hc pc0.e_pos hε
  have hwk := checkPlaceK_bcAt S₀ S C B π w hw μk πj hμk hμkirr hdvd hπj hπjirr hroot
  have pck := Risch.GC.K.placeCheck_of hwk
  have := Risch.GC.K.placeW_isMaximal hεK pck
  obtain ⟨hu1, hu2⟩ := Risch.GC.K.unif_facts hεK hmaxK pck
  have hval := Risch.GC.K.isPlaceValuation_of_uniformizer _ _ _
    (Risch.GC.K.zOC hmaxK (PlaceWK.bcAt S w μk πj).unif) hu1 hu2
  have hlo := Risch.GC.K.placeW_liesOver hεK pck
  have hne : Risch.GC.K.placeW hεK ≠ ⊥ := by
    intro h0
    have hmem : CPolynomial.toPoly πj ∈ (Risch.GC.K.placeW hεK).under (Polynomial K) := by
      rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap, h0, Ideal.mem_bot] at hmem
    exact hπjirr.ne_zero (Risch.GC.K.algebraMap_OC_injective _ (hmem.trans (map_zero _).symm))
  let Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)) :=
    ⟨Risch.GC.K.placeW hεK, Ideal.IsMaximal.isPrime inferInstance, hne⟩
  exact ⟨Q, ⟨εK, hεK, hval⟩, ebc_liesOver C S πj hdvd hε hmap hεK P hPv Q hval⟩


/-! ### Points -/

section Pts

open Risch.G5.K

local notation "𝕂" => PadicAlgCl 2

set_option synthInstance.maxHeartbeats 200000 in
/-- `pt_root_injective_ofσ` with its support hypotheses replaced by the basis facts and the place check
(as `overPl_iff_root_ofσ'`). -/
theorem lb_pt_root_injective {L : Type} [Field L] [DecidableEq L] [CharZero L] {V : Type} [Inhabited V]
    (S : IrrCertSystem L V) (σ : L →+* 𝕂) (C : Curve L) [Fact (Irreducible C.toPolyK)] (f : Poly L)
    (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK L) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis L) (mc : MaxCert L) (hmax : Risch.GC.K.BasisFacts C B mc) (π : Poly L)
    (w : Risch.GC.K.PlaceWK L V) (pc : Risch.GC.K.PlaceCheck S C B π w)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : Risch.GC.K.PlaceIs C w v.asIdeal) (θ₁ θ₂ : 𝕂)
    (h₁ : (CPolynomial.toPoly w.μ).eval₂ σ θ₁ = 0) (h₂ : (CPolynomial.toPoly w.μ).eval₂ σ θ₂ = 0)
    (hα : (CPolynomial.toPoly w.α).eval₂ σ θ₁ = (CPolynomial.toPoly w.α).eval₂ σ θ₂)
    (hy : (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ₁ = (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ₂) :
    θ₁ = θ₂ := by
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, -⟩ := hv
  have hσ := lift_eq_of_res_eqK hε f hf gw hgw hmax pc hys (embAtσ σ w.μ θ₁ h₁) (embAtσ σ w.μ θ₂ h₂)
    (fun a => by simp [embAtσ]) (by rw [embAt_evσ, embAt_evσ, hα]) (by rw [embAt_evσ, embAt_evσ, hy])
  have := congrArg (fun τ : Risch.GC.K.Kμ w.μ →+* 𝕂 => τ (AdjoinRoot.root _)) hσ
  simpa only [embAt_rootσ] using this

lemma lb_eval₂_mapP (τ : K →+* 𝕂) (a : Poly ℚ) (θ : 𝕂) :
    (CPolynomial.toPoly (mapP (K := K) a)).eval₂ τ θ =
      (CPolynomial.toPoly a).eval₂ (τ.comp (Rat.castHom K)) θ := by
  rw [ebc_toPoly_mapP, Polynomial.eval₂_map]

variable (K) in
lemma lb_inRK_bcMap (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (z : FF C) (b : Fin C.n → ℚ[X]) (hz : InRK C z b) :
    InRK (C.baseChange K) (bcMap K C z) (fun k => (b k).map (Rat.castHom K)) := by
  rw [hz, InRK, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, bcMap_y, bcMap_algebraMap, ratBC_algebraMap]

/-- A point over `Q'` (through `τ`) is over `P` (through `τ ∘ (ℚ → K)`) when `Q'` lies over `P`. -/
lemma lb_overPl_down (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (f : Poly ℚ) (τ : K →+* 𝕂) (P : HeightOneSpectrum (OC C))
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) (ξ η : 𝕂)
    (h : OverPlσ τ (C.baseChange K) (mapP f) (.inl Q') (some (ξ, η))) :
    OverPlσ (τ.comp (Rat.castHom K)) C f (.inl P) (some (ξ, η)) := by
  obtain ⟨hon, hvan⟩ := h
  refine ⟨hon.trans (lb_eval₂_mapP τ f ξ), fun z b hz hzv => ?_⟩
  have h1 := hvan (bcMap K C z) (fun k => (b k).map (Rat.castHom K)) (lb_inRK_bcMap K C z b hz) (by
    rw [hlo.2 z]
    exact pow_lt_one₀ zero_le hzv (by have := hlo.1; omega))
  rw [← h1]
  unfold evKσ
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_map]

lemma lb_mapP_derivative (f : Poly ℚ) :
    mapP (K := K) (CPolynomial.derivative f) = CPolynomial.derivative (mapP (K := K) f) := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.derivative_toPoly, ebc_toPoly_mapP, ebc_toPoly_mapP, CPolynomial.derivative_toPoly,
    Polynomial.derivative_map]

variable (K) in
/-- The Bézout witness of `f, f'` mapped to `K`. -/
lemma lb_goodW {f : Poly ℚ} (gw : Risch.GC.K.GoodWK ℚ)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) :
    ∃ gwK : Risch.GC.K.GoodWK K, gwK.s * mapP f + gwK.t * CPolynomial.derivative (mapP f) = 1 := by
  refine ⟨⟨mapP gw.s, mapP gw.t⟩, ?_⟩
  have h := congrArg (mapP (K := K)) hgw
  rw [map_add, map_mul, map_mul, map_one, lb_mapP_derivative] at h
  exact h

omit [DecidableEq K] [CharZero K] in
/-- A root of a product of polynomials is a root of a factor. -/
lemma lb_root_factor (τ : K →+* 𝕂) (μs : List (Poly K)) (θ : 𝕂)
    (h : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0) :
    ∃ μk ∈ μs, (CPolynomial.toPoly μk).eval₂ τ θ = 0 := by
  rw [← Polynomial.coe_eval₂RingHom, map_list_prod, List.prod_eq_zero_iff, List.map_map,
    List.mem_map] at h
  obtain ⟨μk, hm, h0⟩ := h
  exact ⟨μk, hm, h0⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **(iii) Completeness.** Every finite place over `P` is the place of some factor's witness. -/
theorem lb_place_complete (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (gw : Risch.GC.K.GoodWK ℚ) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) :
    ∃ μk ∈ μs, Q' = Q μk := by
  have pc0 := Risch.GC.K.placeCheck_of hw
  have hfQ : Risch.GC.K.superF C = some f := hf
  have hfK := cb_superF_bc K C hf
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have := hK
  let τ : K →+* 𝕂 := (IsAlgClosed.lift (R := ℚ) (S := K) (M := 𝕂)).toRingHom
  obtain ⟨ξ, η, hpt⟩ := pt_exists_over (C.baseChange K) (mapP f) hfK τ Q'
  have hptP := lb_overPl_down C f τ P Q' hlo ξ η hpt
  obtain ⟨θ, hθ, hpeq⟩ := (Risch.G5.K.overPl_iff_root_ofσ' (S := S₀) (τ.comp (Rat.castHom K)) C f hfQ
    gw hgw B mc hmax π w pc0 P hP _).1 hptP
  have hθK : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0 := by
    rw [← hprod, lb_eval₂_mapP]; exact hθ
  obtain ⟨μk, hm, hθμ⟩ := lb_root_factor τ μs θ hθK
  have hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ) :=
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hm)
  have hwk := checkPlaceK_bcAt S₀ S C B π w hw μk (πj μk) (hμk μk hm) (hμkirr μk hm) hdvd
    (hπj μk hm) (hπjirr μk hm) (hroot μk hm)
  have pck := Risch.GC.K.placeCheck_of hwk
  have hover := (Risch.G5.K.overPl_iff_root_ofσ' (S := S) τ (C.baseChange K) (mapP f) hfK gwK hgwK
    (OrderBasis.bc B) (MaxCert.bc mc) hmaxK (πj μk) (PlaceWK.bcAt S w μk (πj μk)) pck (Q μk)
    (hQ μk hm) (some (ξ, η))).2 ⟨θ, hθμ, by
      rw [hpeq]
      show _ = some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ,
        (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ)
      rw [cbc_lget_map, lb_eval₂_mapP, lb_eval₂_mapP]⟩
  exact ⟨μk, hm, pt_place_unique (C.baseChange K) (mapP f) hfK gwK hgwK τ Q' (Q μk) ξ η hpt hover⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Distinct factors give distinct places.** -/
theorem lb_place_distinct (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (gw : Risch.GC.K.GoodWK ℚ) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    {μk μk' : Poly K} (hm : μk ∈ μs) (hm' : μk' ∈ μs) (hne : μk ≠ μk') :
    Q μk ≠ Q μk' := by
  intro hQQ
  have pc0 := Risch.GC.K.placeCheck_of hw
  have hfQ : Risch.GC.K.superF C = some f := hf
  have hfK := cb_superF_bc K C hf
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have := hK
  let τ : K →+* 𝕂 := (IsAlgClosed.lift (R := ℚ) (S := K) (M := 𝕂)).toRingHom
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hpc : ∀ ν (hν : ν ∈ μs), Risch.GC.K.PlaceCheck S (C.baseChange K) (OrderBasis.bc B)
      (πj ν) (PlaceWK.bcAt S w ν (πj ν)) := fun ν hν => Risch.GC.K.placeCheck_of
    (checkPlaceK_bcAt S₀ S C B π w hw ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν))
  have hiff := fun ν (hν : ν ∈ μs) (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
      (hv : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) v.asIdeal) =>
    Risch.G5.K.overPl_iff_root_ofσ' (S := S) τ (C.baseChange K) (mapP f) hfK gwK hgwK
      (OrderBasis.bc B) (MaxCert.bc mc) hmaxK (πj ν) (PlaceWK.bcAt S w ν (πj ν)) (hpc ν hν) v hv
  -- a root of `μk`
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero τ (CPolynomial.toPoly μk)
    (Polynomial.degree_pos_of_irreducible (hμkirr μk hm)).ne'
  set pt : Risch.G5.PtK 𝕂 := some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ,
    (CPolynomial.toPoly (mapP (lget w.ys 0))).eval₂ τ θ) with hpt
  have hov : OverPlσ τ (C.baseChange K) (mapP f) (.inl (Q μk)) pt := by
    refine (hiff μk hm (Q μk) (hQ μk hm) pt).2 ⟨θ, hθ, ?_⟩
    show _ = some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ,
      (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ)
    rw [cbc_lget_map]
  rw [hQQ] at hov
  obtain ⟨θ', hθ', hpeq⟩ := (hiff μk' hm' (Q μk') (hQ μk' hm') pt).1 hov
  change some _ = some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ',
      (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ') at hpeq
  rw [cbc_lget_map, Option.some.injEq, Prod.mk.injEq] at hpeq
  rw [lb_eval₂_mapP, lb_eval₂_mapP, lb_eval₂_mapP, lb_eval₂_mapP] at hpeq
  have hμroot : ∀ ν ∈ μs, ∀ t : 𝕂, (CPolynomial.toPoly ν).eval₂ τ t = 0 →
      (CPolynomial.toPoly w.μ).eval₂ (τ.comp (Rat.castHom K)) t = 0 := fun ν hν t ht => by
    obtain ⟨g, hg⟩ := hdvdOf ν hν
    rw [← lb_eval₂_mapP, hg, Polynomial.eval₂_mul, ht, zero_mul]
  have heq : θ = θ' := lb_pt_root_injective S₀ (τ.comp (Rat.castHom K)) C f hfQ gw hgw B mc hmax π w
    pc0 P hP θ θ' (hμroot μk hm θ hθ) (hμroot μk' hm' θ' hθ') hpeq.1 hpeq.2
  have hθ'' : (CPolynomial.toPoly μk').eval₂ τ θ' = 0 := hθ'
  subst heq
  obtain ⟨a, b, hab⟩ := hcop μk hm μk' hm' hne
  have h1 := congrArg (Polynomial.eval₂ τ θ) hab
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hθ, hθ'', mul_zero, mul_zero,
    add_zero, Polynomial.eval₂_one] at h1
  exact zero_ne_one h1

/-- A Bézout witness for `f, f'` from squarefreeness (characteristic 0). -/
lemma lb_goodW_of_squarefree {f : Poly ℚ} (hsq : Squarefree (CPolynomial.toPoly f)) :
    ∃ gw : Risch.GC.K.GoodWK ℚ, gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  obtain ⟨a, b, hab⟩ : (CPolynomial.toPoly f).Separable := PerfectField.separable_iff_squarefree.2 hsq
  refine ⟨⟨CPolynomial.ringEquiv.symm a, CPolynomial.ringEquiv.symm b⟩, ?_⟩
  apply CPolynomial.ringEquiv.injective
  simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply, CPolynomial.ringEquiv_apply,
    CPolynomial.derivative_toPoly]
  exact hab

/-! ### The three results on the closed-form bases (`powB`, `mcPow`) -/

/-- (ii) on the closed-form bases, from (c0)–(c1) (generalized in place, ADR 0060 S3). -/
theorem lb_exists_place_bc_powB_of (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μk πj : Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CPolynomial.toPoly πj))
    (hroot : nred μk (sevalQ μk 1 πj [mapP w.α]).head! = 0) :
    ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk πj) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 :=
  lb_exists_place_bc S₀ S C (powB C.n) (M1.mcPow C) (cb_basisFacts_powB_of K C hC01) π w hw P hP μk πj
    hμk hμkirr hdvd hπj hπjirr hroot

/-- **(ii) on the closed-form bases.** -/
theorem lb_exists_place_bc_powB (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μk πj : Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CPolynomial.toPoly πj))
    (hroot : nred μk (sevalQ μk 1 πj [mapP w.α]).head! = 0) :
    ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk πj) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 :=
  lb_exists_place_bc_powB_of S₀ S C (M1.checkC01_mcPow C h) π w hw P hP μk πj hμk hμkirr hdvd hπj hπjirr hroot

/-- `lb_place_complete_powB` from its inputs (generalized in place, ADR 0060 S3). -/
theorem lb_place_complete_powB_of (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) :
    ∃ μk ∈ μs, Q' = Q μk := by
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  exact lb_place_complete hK S₀ S C hf gw hgw (powB C.n) (M1.mcPow C)
    (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis hC01))
    (cb_basisFacts_powB_of K C hC01) π w hw P hP μs hprod πj hμk hμkirr hπj hπjirr hroot Q hQ Q' hlo

/-- **(iii) on the closed-form bases.** -/
theorem lb_place_complete_powB (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) :
    ∃ μk ∈ μs, Q' = Q μk := by
  obtain ⟨f0, hf0, hsq⟩ := M1.squarefree_of_superM1 h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  exact lb_place_complete_powB_of hK S₀ S C (M1.checkC01_mcPow C h) hf hsq π w hw P hP μs hprod πj hμk hμkirr hπj hπjirr hroot Q hQ Q' hlo

/-- `lb_place_distinct_powB` from its inputs (generalized in place, ADR 0060 S3). -/
theorem lb_place_distinct_powB_of (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    {μk μk' : Poly K} (hm : μk ∈ μs) (hm' : μk' ∈ μs) (hne : μk ≠ μk') :
    Q μk ≠ Q μk' := by
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  exact lb_place_distinct hK S₀ S C hf gw hgw (powB C.n) (M1.mcPow C)
    (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis hC01))
    (cb_basisFacts_powB_of K C hC01) π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot Q hQ hm hm' hne

/-- **Distinct factors give distinct places, on the closed-form bases.** -/
theorem lb_place_distinct_powB (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0)
    (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQ : ∀ μk ∈ μs,
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal)
    {μk μk' : Poly K} (hm : μk ∈ μs) (hm' : μk' ∈ μs) (hne : μk ≠ μk') :
    Q μk ≠ Q μk' := by
  obtain ⟨f0, hf0, hsq⟩ := M1.squarefree_of_superM1 h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  exact lb_place_distinct_powB_of hK S₀ S C (M1.checkC01_mcPow C h) hf hsq π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot Q hQ hm hm' hne

end Pts

end Risch.AlgC.M2
