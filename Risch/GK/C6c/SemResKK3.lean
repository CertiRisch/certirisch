import Risch.GK.C6c.SemResKK2

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the reading at a `K'`-place at infinity is `res_p/e`, at a root

Port of `Risch/GC/C6c/SemRes6.lean`'s `res_inf_coreK` over `K` (any `ι : K →+* K'`, factor system `Fs` over `K'`): as
`res_fin_coreKK` on the chart at infinity, `Ψ = ε ∘ phiInf` for the `K'`-expansion `ε` of `(C_{K'}).atInf` at
`bcAt w μₖ`; GK's `res_inf_bc` reads through `ε ∘ bcMapInf` (`phiInf_bcMap`) at C4's lifted witness
(`eps_liftInfC`), with `hεK` from the expansion's constant clause (`bcMapInf_constK`, `iotaBK_const`); the uniformizer
`w.unif` comes from `FF C.atInf` through `bcMapInf_vecLK`. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open Risch.GC.C6c (RelV val_eq_of_ot ot_ofPS_one ld_inv_single_ne)
open Risch.GCInt (DPlace)
open Risch.AlgC (IrrCertSystem FactorSystem)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSRKK3 {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) :
    Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Real

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] [Differential K]
  [Fact (∀ c : K, c′ = 0)]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K')
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]
variable {B : OrderBasis K} {mc : MaxCert K} (Fs : FactorSystem K')

/-- **At a `K'`-place at infinity** (over `K`). -/
theorem res_inf_coreKK (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) {Bi : OrderBasis K}
    {mci : MaxCert K} (hBi : checkMax inp.C.atInf Bi mci = true) {sK : Risch.GC.K.WSuppK K' Unit}
    (hsK : Risch.GC.K.SuppFacts Fs.toIrrCert (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi)
      (CM.mapMC ι mci) sK)
    (r : BElt K) (hd : r.d ≠ 0) {w : Risch.GC.K.PlaceWK K Unit}
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK).places) {μk πI : Poly K'}
    (hμk : μk ∈ Risch.GK.BC.b2_facs Fs (CM.pm ι w.μ))
    (hwK : Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI ∈ sK.inf.places)
    (w' : Risch.GC.K.InfPlace (CM.mapC ι inp.C))
    (hPl : Risch.GC.K.PlaceIs (CM.mapC ι inp.C).atInf (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI)
      w'.1.asIdeal)
    (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) (p : DPlace Ck L) (e : ℕ)
    (hpQ : Risch.GC.C6c.DOverG (embRKK ι R τ hτ) p (.inr w') e) :
    μk.leadingCoeff = 1 ∧ Irreducible (tp μk) ∧ ∃ θ : Ck, ((tp μk).map τ).eval θ = 0 ∧
      (tp w.μ).eval₂ (algebraMap K Ck) θ = 0 ∧ w.μ ≠ 0 ∧
      ∀ rv : Poly K, Risch.GK.C4.readInfC inp.C B r w = some rv →
        p.res (phiK R hC (BElt.val inp.C B r)) = (e : Ck) * (tp rv).eval₂ (algebraMap K Ck) θ := by
  classical
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hC.hl (Fact.out)⟩
  have : Fact (Irreducible (CM.mapC ι inp.C).atInf.toPolyK) := inferInstance
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
        exact Polynomial.irreducible_X)
  have pc := Risch.GK.C4.placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK) hw
  have : Fact (Irreducible (tp w.μ)) := ⟨(Sk K).sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hμ0 : CM.pm ι w.μ ≠ 0 := Risch.GK.BC.b2_mapP_ne_zero ι pc.μlc
  have hdvd := Risch.GK.BC.b2_facs_dvd Fs hμ0 hμk
  have : Fact (Irreducible (tp μk)) := ⟨Risch.GK.BC.b2_facs_irr Fs hμ0 hμk⟩
  have : CharZero (AdjoinRoot (tp μk)) :=
    charZero_of_injective_algebraMap (algebraMap K' (AdjoinRoot (tp μk))).injective
  have : CharZero (AdjoinRoot (tp (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).μ)) :=
    ‹CharZero (AdjoinRoot (tp μk))›
  have : Fact (Irreducible (tp (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).μ)) := ‹Fact (Irreducible (tp μk))›
  set ι' := iotaBK ι w.μ μk hdvd with hι'
  -- the `K'`-expansion at infinity
  obtain ⟨ε, hε, hval⟩ := hPl
  set VK := (w'.1.valuation (FF (CM.mapC ι inp.C).atInf)).comap
    (Risch.GC.K.phiInf (CM.mapC ι inp.C)).toRingHom with hVKdef
  set Ψ := ε.comp (Risch.GC.K.phiInf (CM.mapC ι inp.C)).toRingHom with hΨdef
  have hΨI : ∀ a, a ≠ 0 → (ε a).orderTop =
      ((-(w'.1.valuation (FF (CM.mapC ι inp.C).atInf) a).log : ℤ) : WithTop ℤ) :=
    fun a ha => Risch.GC.K.orderTop_eq_log hε w'.1 hval a ha
  have hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(VK a).log : ℤ) : WithTop ℤ) := fun a ha => by
    have h := hΨI (Risch.GC.K.phiInf _ a) ((_root_.map_ne_zero _).2 ha)
    rw [hΨdef, hVKdef, RingHom.comp_apply, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, h]
  have hΨc : ∀ c : K', Ψ (algebraMap K' _ c) = HahnSeries.C (algebraMap K' (AdjoinRoot (tp μk)) c) := fun c => by
    rw [hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_const]
    exact hε.2.2.2 c
  have hεx : (ε.comp (Risch.GK.BC.bcMapInf ι inp.C)) (xF inp.C.atInf) =
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map ι' (Risch.GC.K.xPS w)) := by
    rw [RingHom.comp_apply, Risch.GK.BC.bcMapInf_x]
    exact hε.1.trans (xSeries_bcAtK ι _ _ _ _ hdvd)
  have hεy : ∀ k < w.ys.length, ((ε.comp (Risch.GK.BC.bcMapInf ι inp.C)) (yF inp.C.atInf)).coeff (k : ℤ) =
      ι' (Risch.GC.K.ev w.μ (lget w.ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, Risch.GK.BC.bcMapInf_y]
    refine (hε.2.1 k (by simpa [Risch.GK.BC.PlaceWK.bcAt] using hk)).trans ?_
    show AdjoinRoot.mk _ (tp (lget (w.ys.map (CM.pm ι)) k)) = _
    rw [Risch.GK.BC.cbc_lget_map, hι', iotaBK_ev]
    rfl
  have hεK : ∀ a : K, (ε.comp (Risch.GK.BC.bcMapInf ι inp.C)) (algebraMap K (FF inp.C.atInf) a) =
      HahnSeries.C (ι' (algebraMap K (Risch.GC.K.Kμ w.μ) a)) := by
    intro a
    rw [RingHom.comp_apply, Risch.GK.BC.bcMapInf_constK, hε.2.2.2, hι', iotaBK_const]
    rfl
  have hc1 : Risch.GC.K.ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev w.μ) pc.c_unit
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hα : Risch.GC.K.ev w.μ w.α = 0 := by
    have h1 := (Risch.GC.K.X_pow_dvd_rho_pi pc 1).2 pc.e_pos
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly] at h1
    have h2 : Risch.GC.K.rhoW w Polynomial.X = Risch.GC.K.xPS w := by simp [Risch.GC.K.rhoW]
    rw [h2, Risch.GC.K.xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero] at h1
    exact h1
  have hxI : ε (xF (CM.mapC ι inp.C).atInf) =
      HahnSeries.single (w.e : ℤ) (ι' (Risch.GC.K.ev w.μ w.c)) := by
    have h := hεx
    rw [RingHom.comp_apply, Risch.GK.BC.bcMapInf_x] at h
    rw [h, Risch.GC.K.xPS, hα]
    simp only [map_zero, zero_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    rw [← map_pow, ← map_mul]
    exact Risch.GC.C4.ofPS_C_mul_X_pow (K := AdjoinRoot (tp μk)) _ _
  have hxK : Ψ (xF (CM.mapC ι inp.C)) = (HahnSeries.single (w.e : ℤ) (ι' (Risch.GC.K.ev w.μ w.c)))⁻¹ := by
    rw [hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF,
      map_inv₀, hxI]
    rfl
  have hx : ld (Ψ (xF (CM.mapC ι inp.C))) ≠ 0 := by
    rw [hxK]; exact ld_inv_single_ne _ pc.e_pos ((map_ne_zero_iff ι' ι'.injective).2 hc1)
  -- the residue generator, pulled back through `phiInf`
  have pcK := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hsK.fibInf).1 _ hwK)
  obtain ⟨G0, hG0⟩ := Risch.GC.K.resW_surjective hε hsK.inf pcK (AdjoinRoot.root (tp μk))
  have hσ : ∀ z, ε z.1 = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε z) := fun z =>
    (Risch.GC.K.ofPS_sigma _ _ _ z).symm
  set G := (Risch.GC.K.phiInf (CM.mapC ι inp.C)).symm G0.1 with hGdef
  have hΨG : Ψ G = ε G0.1 := by
    rw [hΨdef, hGdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have hVG : ∀ a, VK ((Risch.GC.K.phiInf (CM.mapC ι inp.C)).symm a) =
      w'.1.valuation (FF (CM.mapC ι inp.C).atInf) a := fun a => by
    rw [hVKdef, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have hG : VK G ≤ 1 := by
    rw [hGdef, hVG]; exact HeightOneSpectrum.valuation_le_one (K := FF (CM.mapC ι inp.C).atInf) w'.1 G0
  have hGr : (Ψ G).coeff 0 = AdjoinRoot.root (tp μk) := by
    rw [hΨG, hσ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hG0
  -- the uniformizer, from `FF C.atInf`
  have hμmK : (tp μk).Monic := Risch.GC.K.monic_of_lc pcK.μlc
  have hu := Risch.GC.K.uniformizer_order hε hsK.inf hμmK
    (T := max ((Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).M + 1)
      ((Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).ys.length + 1)) (by omega) _ pcK.unif.1 pcK.unif.2
  set z := (Risch.GC.K.phiInf inp.C).symm (Risch.GC.K.vecL Bi inp.C.atInf w.unif)
  have hzK : Risch.GC.K.phiInf (CM.mapC ι inp.C) (Risch.GK.BC.bcMap ι inp.C z) =
      (Risch.GC.K.zOC hsK.inf (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).unif).1 := by
    have h := RingHom.congr_fun (Risch.GK.BC.phiInf_bcMap ι inp.C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
    rw [h, show Risch.GC.K.phiInf inp.C z = Risch.GC.K.vecL Bi inp.C.atInf w.unif from
      RingEquiv.apply_symm_apply _ _, bcMapInf_vecLK]
    rfl
  have hz : VK (Risch.GK.BC.bcMap ι inp.C z) = WithZero.exp (-1) := by
    have h1 := ot_ofPS_one hu
    rw [← hσ] at h1
    rw [hVKdef, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hzK]
    refine val_eq_of_ot hΨI ?_ h1
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  -- the core
  have hrel : RelV (embRKK ι R τ hτ) VK p e := hpQ
  obtain ⟨θ, hθ, H⟩ := res_coreKK ι R τ hτ hC VK Ψ hΨ hΨc hx hG hGr hz hrel
  refine ⟨Risch.GK.BC.b2_facs_lc Fs hμ0 hμk, Risch.GK.BC.b2_facs_irr Fs hμ0 hμk, θ,
    by rw [eval_map]; exact hθ, root_of_factorK ι τ hτ hdvd hθ, fun h0 => hμm.ne_zero (by rw [h0]; rfl),
    fun rv hrv => ?_⟩
  have hcw := Risch.GK.C4.checkPlaceK_of_fibre hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK) hw
  have pc1 := Risch.GK.C4.placeCheck_liftInfC (B := B) (R := r) hcw
  obtain ⟨q', hq'⟩ := Risch.GK.C4.readInfC_eq inp.C B r w
  rw [hq'] at hrv
  have hεz : ((ε.comp (Risch.GK.BC.bcMapInf ι inp.C)) (yF inp.C.atInf)).coeff (w.ys.length : ℤ) =
      ι' (Risch.GC.K.ev w.μ w.z0) := by
    rw [RingHom.comp_apply, Risch.GK.BC.bcMapInf_y, show (w.ys.length : ℤ) =
      ((Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk πI).ys.length : ℤ) by simp [Risch.GK.BC.PlaceWK.bcAt]]
    refine (hε.2.2.1.trans ?_)
    show AdjoinRoot.mk _ (tp (CM.pm ι w.z0)) = _
    rw [hι', iotaBK_ev]
    rfl
  have hl := Risch.GK.C4.eps_liftInfC (B := B) (R := r) hcw ι' hεx hεy hεz hεK
  have : Fact (Irreducible (tp (Risch.GK.C4.liftInfC inp.C B r w).μ)) := ‹Fact (Irreducible (tp w.μ))›
  have hread := Risch.GK.C6a.res_inf_bc (w := Risch.GK.C4.liftInfC inp.C B r w) hmax
    (show 0 < inp.C.n by have := hC.hn; omega) hd pc1 ι' hεK hεx hl.1 hrv
  have hread' : res (Ψ (Risch.GK.BC.bcMap ι inp.C (BElt.val inp.C B r)) * ld (Ψ (xF (CM.mapC ι inp.C)))) =
      ι' (Risch.GC.K.ev w.μ rv) := by
    have h := RingHom.congr_fun (Risch.GK.BC.phiInf_bcMap ι inp.C) (BElt.val inp.C B r)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
    rw [hxK, hΨdef, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h,
      Risch.GK.GCInt.val_eq_vecL, ← div_eq_mul_inv]
    exact hread
  rw [H _ _ hread', hι', iotaBK_ev]
  erw [AdjoinRoot.lift_mk]
  rw [eval₂_pmK ι τ hτ]

end Real

end Risch.GK.C6c
