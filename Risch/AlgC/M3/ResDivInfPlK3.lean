import Risch.AlgC.M3.ResDivInfAlgK3
import Risch.AlgC.M3.ResDivInfPl3

/-!
# ADR 0060 stage S3: the values at a place at infinity over `Kᵢ` (for `res_resDivNFU3`)

**Cyclic-specific.** At the place named by a base-changed witness `bcAt (infW3 D μ B rg) μₖ t` over
`(C.baseChange K).atInf`: `x` has value `exp e`, and for `deg q < g` (`q(B) = 0`) the separator
element `q(yᵉ/x^{d'})` lies in the place: the S2 reading `infW3_sep_reading` transferred by part A's
`cbc_SR_elemSeries`/`cbc_sord`, then GC's `sep_mem` over `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {C : Curve} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- The values at the place of a base-changed witness at infinity. -/
lemma infK_witness_vals (h : kumSqf C = true) {T : PQ} (hT : superF C = some T) (S : IrrCertSystem K W)
    (q μ B : PQ) (rg : List PQ) (hμlc : μ.leadingCoeff = 1) [Fact (Irreducible (tp μ))]
    (hβ : ev μ B ^ (infData3 C).g = algebraMap ℚ (Kμ μ) (infData3 C).ℓ)
    (h0 : Polynomial.aeval (ev μ B) (tp q) = 0)
    (μk : Poly K) (hμklc : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk)) (hdvd : tp μk ∣ tp (mapP μ))
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc (K := K) (biInf C)) (MaxCert.bc (mcInf C)))
    (v0 : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K).atInf))
    (X' : Risch.GC.K.PlaceWK K W)
    (hX : X' = PlaceWK.bcAt S (Risch.GC.K.PlaceW.toK (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg)) μk pXK)
    (ε : FF (C.baseChange K).atInf →+* LaurentSeries (AdjoinRoot (tp X'.μ)))
    (hε : Risch.GC.K.IsExpansion (C.baseChange K).atInf X' (RingEquiv.refl _) ε)
    (hbr : ∀ (z : FF (C.baseChange K).atInf) (k : ℤ), Risch.GC.K.Place.val (C.baseChange K).atInf (.inl v0) z ≤
      WithZero.exp k ↔ (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop) :
    Risch.GC.K.Place.val (C.baseChange K).atInf (.inl v0) (xF (C.baseChange K).atInf) =
      WithZero.exp (-((infData3 C).e : ℤ)) ∧
    (q.natDegree < (infData3 C).g →
      Risch.GC.K.Place.val (C.baseChange K).atInf (.inl v0) (Risch.GC.K.phiInf (C.baseChange K)
        ((tp q).eval₂ (algebraMap ℚ (FF (C.baseChange K)))
          (yF (C.baseChange K) ^ (infData3 C).e * ((xF (C.baseChange K)) ^ (T.natDegree / (infData3 C).g))⁻¹))) < 1) := by
  classical
  have hXα : X'.α = mapP (0 : PQ) := by rw [hX]; rfl
  have hXc : X'.c = mapP (infc3 (infData3 C) μ B) := by rw [hX]; rfl
  have hXe : X'.e = (infData3 C).e := by rw [hX]; rfl
  have hXμ : X'.μ = μk := by rw [hX]; rfl
  haveI : Fact (Irreducible (tp X'.μ)) := by rw [hXμ]; exact ⟨hμkirr⟩
  have hμm : (tp μ).Monic := monic_of_lc hμlc
  have hμkm : (tp μk).Monic := Risch.GC.K.monic_of_lc hμklc
  obtain ⟨hn2, hDn, he1, heg, hrg', hab', hae, hU, hUr, hℓ, hrr, hrN, -⟩ := inf3_ctx h
  obtain ⟨Sk, hxPS, hcB, -⟩ := infW3_series (infData3 C) hn2 he1 heg hrg' (fun he2 => (hab' he2).2) hae hU hUr hℓ
    _ (hrr.trans hrN.le) μ B rg hμm hβ
  refine ⟨?_, fun hq => ?_⟩
  · -- `x`: `ε(t) = c·sᵉ`, `c ≠ 0` mod `μₖ`
    have hc0' : ev μ (infc3 (infData3 C) μ B) ≠ 0 := fun h0' => by rw [h0', zero_mul] at hcB; exact zero_ne_one hcB
    have hndvd : ¬ (tp X'.μ ∣ tp X'.c) := by
      rw [hXc, hXμ]; intro hd
      haveI : Fact (Irreducible (tp μk)) := ⟨hμkirr⟩
      exact (ebc_hc_of hdvd hc0') (AdjoinRoot.mk_eq_zero.2 hd)
    have hcK : Risch.GC.K.ev X'.μ X'.c ≠ 0 := fun h0 => hndvd (AdjoinRoot.mk_eq_zero.1 (by rw [← Risch.GC.K.ev_apply]; exact h0))
    have hα : Risch.GC.K.ev X'.μ X'.α = 0 := by rw [hXα, map_zero, map_zero]
    have hεx : ε (xF (C.baseChange K).atInf) = HahnSeries.single (X'.e : ℤ) (Risch.GC.K.ev X'.μ X'.c) := by
      rw [Risch.GC.K.xF_eq_algebraMap (C := (C.baseChange K).atInf), Risch.GC.K.eps_algebraMap hε,
        Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Risch.GC.K.xPS, hα,
        map_zero, zero_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
        HahnSeries.single_mul_single, zero_add, mul_one]
    have hord : (ε (xF (C.baseChange K).atInf)).orderTop = (((infData3 C).e : ℤ) : WithTop ℤ) := by
      rw [hεx, HahnSeries.orderTop_single hcK, hXe]
    exact val_eq_of_bridge ((infData3 C).e : ℤ) hord (hbr (xF (C.baseChange K).atInf))
  · -- the separator: the ℚ reading, transferred
    obtain ⟨hd, hl, hz, -⟩ := infW3_sep_reading h _ le_rfl μ B rg hμlc hβ q hq
    set w0 := Risch.GC.K.PlaceW.toK (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg) with hw0
    set Tt := max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1) with hTt
    set u := coordsInf3 (infData3 C) q with hu
    have hSR := cbc_SR_elemSeries hμm hμkm hdvd S C.atInf (biInf C) w0 (rfl : w0.μ = μ) pXK Tt u
    have hsN := cbc_sord hμm (Fact.out) hμkm hμkirr hdvd Tt hSR.1
    have hsD := cbc_sord hμm (Fact.out) hμkm hμkirr hdvd Tt hSR.2
    have hXel : X'.elemSeries (C.baseChange K).atInf (OrderBasis.bc (K := K) (biInf C)) Tt (u.map mapP) =
        (PlaceWK.bcAt S w0 μk pXK).elemSeries (C.atInf.baseChange K) (OrderBasis.bc (K := K) (biInf C)) Tt
          (u.map mapP) := by rw [hX]; rfl
    have hXys : X'.ys.length = (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length := by rw [hX]; simp [PlaceWK.bcAt, w0, Risch.GC.K.PlaceW.toK]
    have hd' : sord μ Tt (w0.elemSeries C.atInf (biInf C) Tt u).2 = (infData3 C).e * (infData3 C).sumA := hd
    have hz' : (infData3 C).e * (infData3 C).sumA + 1 ≤ sord μ Tt (w0.elemSeries C.atInf (biInf C) Tt u).1 := hz h0
    have hmem := Risch.GC.K.sep_mem hε hmaxK (by rw [hXμ]; exact hμkm) (T := Tt)
      (by rw [hXys]; exact le_trans (Nat.le_succ _) (le_max_right _ _)) (u.map mapP)
      (by rw [hXel, hXμ, hsD, hd', hXys]; exact hl) (by rw [hXel, hXμ, hsD, hsN, hd']; omega)
    rw [Risch.GC.K.mem_placeIdeal_iff] at hmem
    have hX1 : PowerSeries.X ^ 1 ∣ Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmaxK (u.map mapP)) := by
      rw [pow_one]; exact PowerSeries.X_dvd_iff.2 hmem
    have hord := (Risch.GC.K.ofPS_order_iff _ 1).2 hX1
    rw [Risch.GC.K.ofPS_sigma] at hord
    have hphi : Risch.GC.K.phiInf (C.baseChange K) ((tp q).eval₂ (algebraMap ℚ (FF (C.baseChange K)))
        (yF (C.baseChange K) ^ (infData3 C).e * ((xF (C.baseChange K)) ^ (T.natDegree / (infData3 C).g))⁻¹)) =
        (Risch.GC.K.zOC hmaxK (u.map mapP)).1 := by
      show (Risch.GC.K.phiInf (C.baseChange K) : FF (C.baseChange K) →+* FF (C.baseChange K).atInf) _ = _
      rw [Polynomial.hom_eval₂, show (Risch.GC.K.phiInf (C.baseChange K) : FF (C.baseChange K) →+* FF (C.baseChange K).atInf).comp
        (algebraMap ℚ (FF (C.baseChange K))) = algebraMap ℚ (FF (C.baseChange K).atInf) from RingHom.ext_rat _ _]
      erw [phiInf_uK h hT]
      rw [← vecL_coordsInf3K h hmaxK q hq]
      rfl
    have hle : Risch.GC.K.Place.val (C.baseChange K).atInf (.inl v0) (Risch.GC.K.phiInf (C.baseChange K)
        ((tp q).eval₂ (algebraMap ℚ (FF (C.baseChange K)))
          (yF (C.baseChange K) ^ (infData3 C).e * ((xF (C.baseChange K)) ^ (T.natDegree / (infData3 C).g))⁻¹))) ≤
        WithZero.exp (-1) := by
      rw [hphi, hbr]
      rcases hord with h0' | h1'
      · rw [h0', HahnSeries.orderTop_zero]; exact le_top
      · have hne : ε (Risch.GC.K.zOC hmaxK (u.map mapP)).1 ≠ 0 := by
          intro h0'; rw [h0', HahnSeries.order_zero] at h1'; norm_num at h1'
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, neg_neg]; exact_mod_cast h1'
    exact lt_of_le_of_lt hle (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

end Risch.AlgC.M3
