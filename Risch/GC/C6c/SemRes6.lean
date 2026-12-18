import Risch.GC.C6c.SemRes5

/-!
# ADR 0065 C6c-6 (C6-4) over `Kᵢ` at infinity: `res_inf_coreK`

As `res_fin_coreK`, on the chart at infinity: `Ψ = ε ∘ phiInf` for the `K`-expansion `ε` of `(C_K).atInf` at
`bcAt w μₖ`; C6a's `res_inf_bc` reads through `ε ∘ bcMapInf` (`phiInf_bcMap`), and the uniformizer `w.unif` comes from
`FF C.atInf` through `bcMapInf_vecL`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C2 Risch.GC.C4
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR6 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-! ## `bcMapInf` on coordinates -/

section BCInf

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)]

lemma bcMapInf_iota (p : Polynomial ℚ) :
    bcMapInf K C (algebraMap (Polynomial ℚ) (FF C.atInf) p) =
      algebraMap (Polynomial K) (FF (C.baseChange K).atInf) (p.map (Rat.castHom K)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf), AdjoinRoot.algebraMap_eq, bcMapInf,
    AdjoinRoot.lift_of, RingHom.comp_apply, ratBC_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma bcMapInf_yval (u : List PQ) :
    bcMapInf K C (Risch.GC.K.yval C.atInf u) = Risch.GC.K.yval (C.baseChange K).atInf (u.map (mapP (K := K))) := by
  rw [Risch.GC.K.yval_eq_sum C.atInf u u.length le_rfl,
    Risch.GC.K.yval_eq_sum (C.baseChange K).atInf _ u.length (by simp), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, bcMapInf_y, bcMapInf_iota, cbc_lget_map, ebc_toPoly_mapP]

lemma bcMapInf_bE (B : OrderBasis) (j : ℕ) :
    bcMapInf K C (Risch.GC.K.bE C.atInf B j) = Risch.GC.K.bE (C.baseChange K).atInf (OrderBasis.bc (K := K) B) j := by
  unfold Risch.GC.K.bE
  rw [map_mul, map_inv₀, bcMapInf_yval, bcMapInf_iota]
  have h1 : (OrderBasis.bc (K := K) B).den = B.den.map mapP := rfl
  have h2 : (OrderBasis.bc (K := K) B).num = B.num.map (·.map mapP) := rfl
  rw [h1, h2, cbc_lget_map, ebc_toPoly_mapP]
  congr 3
  rw [show ([] : List (Poly K)) = List.map (mapP (K := K)) [] from rfl, List.getD_map]

lemma bcMapInf_vecL (B : OrderBasis) (u : List PQ) :
    bcMapInf K C (vecL B C.atInf u) =
      Risch.GC.K.vecL (OrderBasis.bc (K := K) B) (C.baseChange K).atInf (u.map (mapP (K := K))) := by
  unfold vecL Risch.GC.K.vecL
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, bcMapInf_iota, cbc_lget_map, ebc_toPoly_mapP]
  congr 1
  exact bcMapInf_bE C B i

end BCInf

lemma ld_inv_single_ne {K : Type} [Field K] [CharZero K] (e : ℕ) (he : 1 ≤ e) {c : K} (hc : c ≠ 0) :
    ld (HahnSeries.single (e : ℤ) c : LaurentSeries K)⁻¹ ≠ 0 := by
  have hinv : (HahnSeries.single (e : ℤ) c : LaurentSeries K)⁻¹ = HahnSeries.single (-(e : ℤ)) c⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl
  rw [hinv, Risch.GCInt.ld_single]
  intro h
  have := congrArg (fun f : LaurentSeries K => f.coeff (-(e : ℤ) - 1)) h
  simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at this
  exact mul_ne_zero (by exact_mod_cast (show (-(e : ℤ)) ≠ 0 by omega)) (inv_ne_zero hc) this

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {B : OrderBasis} {mc : MaxCert} (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]

/-- **At a `K`-place at infinity.** -/
theorem res_inf_coreK (hC : CHyp inp.C) (hB : checkMax inp.C B mc = true) {Bi : OrderBasis} {mci : MaxCert}
    (hBi : checkMax inp.C.atInf Bi mci = true) {sK : Risch.GC.K.WSuppK (NF P) Unit}
    (hsK : Risch.GC.K.SuppFacts (F P).toIrrCert (inp.C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) sK)
    (r : BElt) (hd : r.d ≠ 0) {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hw : w ∈ (fibreC2 F S inp.C.atInf Bi mci pX).places) {μk πI : Poly (NF P)}
    (hμk : μk ∈ b2_facs (F P) (mapP w.μ)) (hwK : PlaceWK.bcAt (F P).toIrrCert w μk πI ∈ sK.inf.places)
    (w' : Risch.GC.K.InfPlace (inp.C.baseChange (NF P)))
    (hPl : Risch.GC.K.PlaceIs (inp.C.baseChange (NF P)).atInf (PlaceWK.bcAt (F P).toIrrCert w μk πI) w'.1.asIdeal)
    (τ : NF P →+* Ck) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverK (NF P) R τ p (.inr w') e) :
    μk.leadingCoeff = 1 ∧ Irreducible (tp μk) ∧ ∃ θ : Ck, ((tp μk).map τ).eval θ = 0 ∧ IsIntegral ℚ θ ∧
      (∀ g : FF inp.C, ∃ q : (NF P)[X], p.res (phiC R hC g) = (e : Ck) * q.eval₂ τ θ) ∧
      ∀ rv : PQ, readInfC inp.C B r (ofK w) = some rv →
        p.res (phiC R hC (BElt.val inp.C B r)) = (e : Ck) * (tp rv).eval₂ (algebraMap ℚ Ck) θ := by
  classical
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hC.hl (Fact.out)⟩
  have hmax : BasisFacts inp.C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have pc := placeCheck_ofK hfw (fibreC2_π F S inp.C.atInf Bi mci pX) hw
  have : Fact (Irreducible (tp (ofK w).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hμ0 : mapP (K := NF P) w.μ ≠ 0 := by
    rw [Ne, mapRingHom_eq_zero_iff]
    intro h0
    exact hμm.ne_zero (by rw [show (ofK w).μ = w.μ from rfl, h0, CPolynomial.toPoly_zero])
  have hdvd := b2_facs_dvd (F P) hμ0 hμk
  have : Fact (Irreducible (tp μk)) := ⟨b2_facs_irr (F P) hμ0 hμk⟩
  have : CharZero (AdjoinRoot (tp μk)) :=
    charZero_of_injective_algebraMap (algebraMap (NF P) (AdjoinRoot (tp μk))).injective
  have hdvd' : tp μk ∣ tp (mapP (ofK w).μ) := hdvd
  have : CharZero (AdjoinRoot (tp (PlaceWK.bcAt (F P).toIrrCert w μk πI).μ)) := ‹CharZero (AdjoinRoot (tp μk))›
  have : Fact (Irreducible (tp (PlaceWK.bcAt (F P).toIrrCert w μk πI).μ)) := ‹Fact (Irreducible (tp μk))›
  set ι := Risch.GC.C6a.iotaB (ofK w).μ μk hdvd' with hι
  -- the `K`-expansion at infinity
  obtain ⟨ε, hε, hval⟩ := hPl
  set VK := (w'.1.valuation (FF (inp.C.baseChange (NF P)).atInf)).comap
    (Risch.GC.K.phiInf (inp.C.baseChange (NF P))).toRingHom with hVKdef
  set Ψ := ε.comp (Risch.GC.K.phiInf (inp.C.baseChange (NF P))).toRingHom with hΨdef
  have hΨI : ∀ a, a ≠ 0 → (ε a).orderTop =
      ((-(w'.1.valuation (FF (inp.C.baseChange (NF P)).atInf) a).log : ℤ) : WithTop ℤ) :=
    fun a ha => Risch.GC.K.orderTop_eq_log hε w'.1 hval a ha
  have hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(VK a).log : ℤ) : WithTop ℤ) := fun a ha => by
    have h := hΨI (Risch.GC.K.phiInf _ a) ((_root_.map_ne_zero _).2 ha)
    rw [hΨdef, hVKdef, RingHom.comp_apply, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, h]
  have hΨc : ∀ c : NF P, Ψ (algebraMap (NF P) _ c) = HahnSeries.C (algebraMap (NF P) _ c) := fun c => by
    rw [hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_const]
    exact hε.2.2.2 c
  have hεx : (ε.comp (bcMapInf (NF P) inp.C)) (xF inp.C.atInf) = HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.map ι (xPS (ofK w))) := by
    rw [RingHom.comp_apply, bcMapInf_x]
    exact hε.1.trans (Risch.GC.C6a.xSeries_bcAt _ _ _ _ hdvd')
  have hεy : ∀ k < (ofK w).ys.length, ((ε.comp (bcMapInf (NF P) inp.C)) (yF inp.C.atInf)).coeff (k : ℤ) =
      ι (ev (ofK w).μ (lget (ofK w).ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, bcMapInf_y]
    have hk' : k < w.ys.length := hk
    refine (hε.2.1 k (by simpa [PlaceWK.bcAt] using hk')).trans ?_
    show AdjoinRoot.mk _ (tp (lget (w.ys.map mapP) k)) = _
    rw [cbc_lget_map, hι, Risch.GC.C6a.iotaB_ev]
    rfl
  have hc1 : ev (ofK w).μ (ofK w).c ≠ 0 := by
    intro h0
    have := congrArg (ev (ofK w).μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hα : ev (ofK w).μ (ofK w).α = 0 := by
    have h1 := (X_pow_dvd_rho_pi pc 1).2 pc.e_pos
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly] at h1
    have h2 : rhoW (ofK w) Polynomial.X = xPS (ofK w) := by simp [rhoW]
    rw [h2, xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero] at h1
    exact h1
  have hxI : ε (xF (inp.C.baseChange (NF P)).atInf) = HahnSeries.single ((ofK w).e : ℤ) (ι (ev (ofK w).μ (ofK w).c)) := by
    have h := hεx
    rw [RingHom.comp_apply, bcMapInf_x] at h
    rw [h, xPS, hα]
    simp only [map_zero, zero_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    rw [← map_pow, ← map_mul]
    exact Risch.GC.C4.ofPS_C_mul_X_pow (K := AdjoinRoot (tp μk)) _ _
  have hxK : Ψ (xF (inp.C.baseChange (NF P))) =
      (HahnSeries.single ((ofK w).e : ℤ) (ι (ev (ofK w).μ (ofK w).c)))⁻¹ := by
    rw [hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF,
      map_inv₀, hxI]
    rfl
  have hx : ld (Ψ (xF (inp.C.baseChange (NF P)))) ≠ 0 := by
    rw [hxK]; exact ld_inv_single_ne _ pc.e_pos ((map_ne_zero_iff ι ι.injective).2 hc1)
  -- the residue generator, pulled back through `phiInf`
  have pcK := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hsK.fibInf).1 _ hwK)
  obtain ⟨G0, hG0⟩ := Risch.GC.K.resW_surjective hε hsK.inf pcK (AdjoinRoot.root (tp μk))
  have hσ : ∀ z, ε z.1 = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε z) := fun z =>
    (Risch.GC.K.ofPS_sigma _ _ _ z).symm
  set G := (Risch.GC.K.phiInf (inp.C.baseChange (NF P))).symm G0.1 with hGdef
  have hΨG : Ψ G = ε G0.1 := by
    rw [hΨdef, hGdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have hVG : ∀ a, VK ((Risch.GC.K.phiInf (inp.C.baseChange (NF P))).symm a) =
      w'.1.valuation (FF (inp.C.baseChange (NF P)).atInf) a := fun a => by
    rw [hVKdef, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have hG : VK G ≤ 1 := by
    rw [hGdef, hVG]; exact HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange (NF P)).atInf) w'.1 G0
  have hGr : (Ψ G).coeff 0 = AdjoinRoot.root (tp μk) := by
    rw [hΨG, hσ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hG0
  -- the uniformizer, from `FF C.atInf`
  have hμmK : (tp μk).Monic := Risch.GC.K.monic_of_lc pcK.μlc
  have hu := Risch.GC.K.uniformizer_order hε hsK.inf hμmK (T := max ((PlaceWK.bcAt (F P).toIrrCert w μk πI).M + 1)
    ((PlaceWK.bcAt (F P).toIrrCert w μk πI).ys.length + 1)) (by omega) _ pcK.unif.1 pcK.unif.2
  set z := (phiInf inp.C).symm (vecL Bi inp.C.atInf w.unif)
  have hzK : Risch.GC.K.phiInf (inp.C.baseChange (NF P)) (bcMap (NF P) inp.C z) =
      (Risch.GC.K.zOC hsK.inf (PlaceWK.bcAt (F P).toIrrCert w μk πI).unif).1 := by
    have h := RingHom.congr_fun (phiInf_bcMap (NF P) inp.C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
    rw [h, show phiInf inp.C z = vecL Bi inp.C.atInf w.unif from RingEquiv.apply_symm_apply _ _, bcMapInf_vecL]
    rfl
  have hz : VK (bcMap (NF P) inp.C z) = WithZero.exp (-1) := by
    have h1 := ot_ofPS_one hu
    rw [← hσ] at h1
    rw [hVKdef, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hzK]
    refine val_eq_of_ot hΨI ?_ h1
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  -- the core
  have hrel : RelV (embRK (NF P) R τ) VK p e := hpQ
  obtain ⟨θ, hθ, H⟩ := res_coreK R hC τ VK Ψ hΨ hΨc hx hG hGr hz hrel
  refine ⟨b2_facs_lc (F P) hμ0 hμk, b2_facs_irr (F P) hμ0 hμk, θ, by rw [eval_map]; exact hθ,
    (root_of_factor P τ hμm hdvd' hθ).2, fun g => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (res (Ψ (bcMap (NF P) inp.C g) * ld (Ψ (xF (inp.C.baseChange (NF P))))))
    refine ⟨q, ?_⟩
    rw [H g _ hq.symm]
    erw [AdjoinRoot.lift_mk]
  · intro rv hrv
    have hcw := checkPlaceK_of_fibre hfw (fibreC2_π F S inp.C.atInf Bi mci pX) hw
    have pc1 := placeCheck_liftInfC (B := B) (R := r) hcw
    obtain ⟨q', hq'⟩ := readInfC_eq inp.C B r (ofK w)
    rw [hq'] at hrv
    have hεz : ((ε.comp (bcMapInf (NF P) inp.C)) (yF inp.C.atInf)).coeff ((ofK w).ys.length : ℤ) =
        ι (ev (ofK w).μ (ofK w).z0) := by
      rw [RingHom.comp_apply, bcMapInf_y, show ((ofK w).ys.length : ℤ) =
        ((PlaceWK.bcAt (F P).toIrrCert w μk πI).ys.length : ℤ) by simp [PlaceWK.bcAt]; rfl]
      refine (hε.2.2.1.trans ?_)
      show AdjoinRoot.mk _ (tp (mapP w.z0)) = _
      rw [hι, Risch.GC.C6a.iotaB_ev]
      rfl
    have hl := eps_liftInfC (B := B) (R := r) hcw ι hεx hεy hεz
    have : Fact (Irreducible (tp (liftInfC inp.C B r (ofK w)).μ)) := ‹Fact (Irreducible (tp (ofK w).μ))›
    have hread := Risch.GC.C6a.res_inf_bc (w := liftInfC inp.C B r (ofK w)) hmax
      (show 0 < inp.C.n by have := hC.hn; omega) hd pc1 ι hεx hl.1 hrv
    have hread' : res (Ψ (bcMap (NF P) inp.C (BElt.val inp.C B r)) * ld (Ψ (xF (inp.C.baseChange (NF P))))) =
        ι (ev (ofK w).μ rv) := by
      have h := RingHom.congr_fun (phiInf_bcMap (NF P) inp.C) (BElt.val inp.C B r)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
      rw [hxK, hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h, val_eq_vecL,
        ← div_eq_mul_inv]
      exact hread
    rw [H _ _ hread', hι, Risch.GC.C6a.iotaB_ev]
    erw [AdjoinRoot.lift_mk]
    rw [M4.P8.eval₂_mapP]

end Real

end Risch.GC.C6c
