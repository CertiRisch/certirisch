import Risch.AlgC.M4.P8.BasesK
import Risch.AlgC.M4.P6.RedDegP
import Risch.AlgC.M4.P6.WitPts
import Risch.AlgC.M2.LocalBC

/-!
# ADR 0062 P8 (§2.29.2 step 2): the places of the base-changed support, locally (class P)

M2's `LocalBC` on class P: the base change of a witnessed ℚ-place `w` (over `P`) to `K` splits `μ_w` into
irreducible factors `μₖ` over `K`, one `K`-place each (`PlaceWK.bcAt`); every place of `C_K` over `P` is one of them
(`place_complete_P`), and distinct factors give distinct places (`place_distinct_P`). M2's proofs use the
superelliptic point model (`OverPlσ`, `pt_place_unique`, `lift_eq_of_res_eqK`); on P the points are P6's
(`OverPlσP`, `overPlσP_iff_root`, `place_uniqueP`, `ncard_ptsP_fin`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 IsDedekindDomain
open Risch.AlgC.M3 (PtK3)

section Roots

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {T : Type} [Field T] [IsAlgClosed T] [CharZero T]

/-- **Distinct roots of `μ_w` give distinct points** (the points over a witnessed place are `deg μ_w`, and the roots
cover them). -/
theorem pt_root_injective_P (τ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {w : Risch.GC.K.PlaceWK K W}
    (hw : Risch.GC.K.checkPlaceK S C B π w = true) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C w v.asIdeal) (θ₁ θ₂ : T)
    (h₁ : (CPolynomial.toPoly w.μ).eval₂ τ θ₁ = 0) (h₂ : (CPolynomial.toPoly w.μ).eval₂ τ θ₂ = 0)
    (hα : (CPolynomial.toPoly w.α).eval₂ τ θ₁ = (CPolynomial.toPoly w.α).eval₂ τ θ₂)
    (hy : (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ₁ = (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ₂) :
    θ₁ = θ₂ := by
  classical
  have pc := Risch.GC.K.placeCheck_of hw
  have hirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  set μT := (CPolynomial.toPoly w.μ).map τ with hμT
  have hμT0 : μT ≠ 0 := (Polynomial.map_ne_zero_iff τ.injective).2 hirr.ne_zero
  -- the roots, distinct (separable in characteristic 0)
  set R := μT.roots.toFinset with hR
  have hsep : μT.Separable := (hirr.separable).map
  have hRcard : R.card = w.μ.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, CPolynomial.natDegree_toPoly]
  have hmemR : ∀ θ, (CPolynomial.toPoly w.μ).eval₂ τ θ = 0 → θ ∈ R := fun θ hθ => by
    rw [hR, Multiset.mem_toFinset, mem_roots hμT0, IsRoot, hμT, eval_map]; exact hθ
  -- the point map and the points over `v`
  set f : T → T × T := fun θ => ((CPolynomial.toPoly w.α).eval₂ τ θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ)
  have hiff := fun q : T × T => overPlσP_iff_root (S := S) τ C hsm B mc hmax π w pc v hv q.1 q.2
  set Pts := {q : T × T | OverPlσP τ C (.inl v) (.inl q)} with hPts
  have hcnt := ncard_ptsP_fin τ C hsm hmax hw v hv
  have hset : {P : PtK3 T | OverPlσP τ C (.inl v) P} = Sum.inl '' Pts := by
    ext P; rcases P with q | u
    · simp [hPts]
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h => h
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective] at hcnt
  have himg : (R.image f : Set (T × T)) = Pts := by
    ext q
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hPts, Set.mem_setOf_eq]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine (hiff (f θ)).2 ⟨θ, ?_, rfl, rfl⟩
      rw [hR, Multiset.mem_toFinset, mem_roots hμT0, IsRoot, hμT, eval_map] at hθ; exact hθ
    · intro hq
      obtain ⟨θ, hθ, h1, h2⟩ := (hiff q).1 hq
      exact ⟨θ, hmemR θ hθ, by rw [Prod.ext_iff]; exact ⟨h1.symm, h2.symm⟩⟩
  have hcard : (R.image f).card = R.card := by
    rw [← Set.ncard_coe_finset, himg, hcnt, hRcard]
  have hinj := Finset.card_image_iff.1 hcard
  exact hinj (hmemR θ₁ h₁) (hmemR θ₂ h₂) (by simp only [f, hα, hy])

end Roots

section Places

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W₀ W : Type} [Inhabited W₀] [Inhabited W]

local notation "𝕂" => PadicAlgCl 2

lemma evalAt_bc (C : Curve) (τ : K →+* 𝕂) (ξ η : 𝕂) :
    evalAt ((C.baseChange K).toPoly.map (mapRingHom τ)) ξ η =
      evalAt (C.toPoly.map (mapRingHom (τ.comp (Rat.castHom K)))) ξ η := by
  rw [Risch.GC.toPoly_baseChange, Polynomial.map_map, mapRingHom_comp]

/-- A point over `Q'` is over the place `P` below it (P's `OverPlσP`; M2's `lb_overPl_down`). -/
lemma overPlσP_down (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (τ : K →+* 𝕂) (P : HeightOneSpectrum (Risch.GC.OC C))
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) (ξ η : 𝕂)
    (h : OverPlσP τ (C.baseChange K) (.inl Q') (.inl (ξ, η))) :
    OverPlσP (τ.comp (Rat.castHom K)) C (.inl P) (.inl (ξ, η)) := by
  obtain ⟨hon, hvan⟩ := h
  refine ⟨(evalAt_bc C τ ξ η).symm.trans hon, fun z b hz hzv => ?_⟩
  have h1 := hvan (bcMap K C z) (fun k => (b k).map (Rat.castHom K)) (lb_inRK_bcMap K C z b hz) (by
    rw [hlo.2 z]
    exact pow_lt_one₀ zero_le hzv (by have := hlo.1; omega))
  rw [← h1]
  unfold Risch.G5.K.evKσ
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_map]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Completeness on P.** Every finite place of `C_K` over `P` is the place of some factor's witness. -/
theorem place_complete_P (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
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
  classical
  have pc0 := Risch.GC.K.placeCheck_of hw
  have := hK
  let τ : K →+* 𝕂 := (IsAlgClosed.lift (R := ℚ) (S := K) (M := 𝕂)).toRingHom
  -- a point over `Q'`
  have := Q'.isMaximal
  letI := Ideal.Quotient.field Q'.asIdeal
  have hfin := Risch.AlgC.M4.kappa_finite (C.baseChange K) Q'
  obtain ⟨hcnt, -⟩ := ncard_overPlσP (C.baseChange K) τ Q' hsmK
  have hne : {q : 𝕂 × 𝕂 | OverPlσP τ (C.baseChange K) (.inl Q') (.inl q)}.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hcnt]; exact Module.finrank_pos.ne'
  obtain ⟨⟨ξ, η⟩, hpt⟩ := hne
  -- the point is over `P`, so it is `(α(θ), ys₀(θ))` for a root `θ` of `μ_w`
  have hptP := overPlσP_down C τ P Q' hlo ξ η hpt
  obtain ⟨θ, hθ, hξ, hη⟩ := (overPlσP_iff_root (S := S₀) (τ.comp (Rat.castHom K)) C hsm B mc hmax π w pc0 P hP
    ξ η).1 hptP
  have hθK : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0 := by
    rw [← hprod, lb_eval₂_mapP]; exact hθ
  obtain ⟨μk, hm, hθμ⟩ := lb_root_factor τ μs θ hθK
  have hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP w.μ) :=
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hm)
  have hwk := checkPlaceK_bcAt S₀ S C B π w hw μk (πj μk) (hμk μk hm) (hμkirr μk hm) hdvd
    (hπj μk hm) (hπjirr μk hm) (hroot μk hm)
  have pck := Risch.GC.K.placeCheck_of hwk
  have hover := (overPlσP_iff_root (S := S) τ (C.baseChange K) hsmK (OrderBasis.bc B) (MaxCert.bc mc) hmaxK
    (πj μk) (PlaceWK.bcAt S w μk (πj μk)) pck (Q μk) (hQ μk hm) ξ η).2 ⟨θ, hθμ, by
      show ξ = (CPolynomial.toPoly (mapP w.α)).eval₂ τ θ
      rw [lb_eval₂_mapP]; exact hξ, by
      show η = (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ
      rw [cbc_lget_map, lb_eval₂_mapP]; exact hη⟩
  exact ⟨μk, hm, place_uniqueP (C.baseChange K) τ hsmK Q' (Q μk) ξ η hpt hover⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Distinct factors give distinct places on P.** -/
theorem place_distinct_P (hK : Algebra.IsAlgebraic ℚ K)
    (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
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
  have := hK
  let τ : K →+* 𝕂 := (IsAlgClosed.lift (R := ℚ) (S := K) (M := 𝕂)).toRingHom
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hpc : ∀ ν (hν : ν ∈ μs), Risch.GC.K.PlaceCheck S (C.baseChange K) (OrderBasis.bc B)
      (πj ν) (PlaceWK.bcAt S w ν (πj ν)) := fun ν hν => Risch.GC.K.placeCheck_of
    (checkPlaceK_bcAt S₀ S C B π w hw ν (πj ν) (hμk ν hν) (hμkirr ν hν) (hdvdOf ν hν)
      (hπj ν hν) (hπjirr ν hν) (hroot ν hν))
  have hiff := fun ν (hν : ν ∈ μs) (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
      (hv : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν (πj ν)) v.asIdeal) (ξ η : 𝕂) =>
    overPlσP_iff_root (S := S) τ (C.baseChange K) hsmK (OrderBasis.bc B) (MaxCert.bc mc) hmaxK (πj ν)
      (PlaceWK.bcAt S w ν (πj ν)) (hpc ν hν) v hv ξ η
  -- a root of `μk`, and its point
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero τ (CPolynomial.toPoly μk)
    (Polynomial.degree_pos_of_irreducible (hμkirr μk hm)).ne'
  have hov : OverPlσP τ (C.baseChange K) (.inl (Q μk))
      (.inl ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ, (CPolynomial.toPoly (mapP (lget w.ys 0))).eval₂ τ θ)) := by
    refine (hiff μk hm (Q μk) (hQ μk hm) _ _).2 ⟨θ, hθ, rfl, ?_⟩
    show _ = (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ
    rw [cbc_lget_map]
  rw [hQQ] at hov
  obtain ⟨θ', hθ', h1, h2⟩ := (hiff μk' hm' (Q μk') (hQ μk' hm') _ _).1 hov
  change _ = (CPolynomial.toPoly (mapP w.α)).eval₂ τ θ' at h1
  change _ = (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ' at h2
  rw [cbc_lget_map] at h2
  rw [lb_eval₂_mapP, lb_eval₂_mapP] at h1 h2
  have hμroot : ∀ ν ∈ μs, ∀ t : 𝕂, (CPolynomial.toPoly ν).eval₂ τ t = 0 →
      (CPolynomial.toPoly w.μ).eval₂ (τ.comp (Rat.castHom K)) t = 0 := fun ν hν t ht => by
    obtain ⟨g, hg⟩ := hdvdOf ν hν
    rw [← lb_eval₂_mapP, hg, Polynomial.eval₂_mul, ht, zero_mul]
  have heq : θ = θ' := pt_root_injective_P (S := S₀) (τ.comp (Rat.castHom K)) C hsm hmax hw P hP θ θ'
    (hμroot μk hm θ hθ) (hμroot μk' hm' θ' hθ') h1 h2
  have hθ'' : (CPolynomial.toPoly μk').eval₂ τ θ' = 0 := hθ'
  subst heq
  obtain ⟨a, b, hab⟩ := hcop μk hm μk' hm' hne
  have h3 := congrArg (Polynomial.eval₂ τ θ) hab
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hθ, hθ'', mul_zero, mul_zero,
    add_zero, Polynomial.eval₂_one] at h3
  exact zero_ne_one h3

end Places

end Risch.AlgC.M4.P8
