import Risch.GK.C6c.SemResKK
import Risch.GK.C6a.ReadBC
import Risch.GK.BC.ExpBC

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the reading at a listed `K'`-place is `res_p/e`, at a root

Port of `Risch/GC/C6c/SemRes5.lean` (`res_fin_coreK`) and `SemRes6.lean` (`bcMapInf_vecL`, `res_inf_coreK`) over `K`,
for any `ι : K →+* K'` and factor system `Fs` over `K'` (the run: `Kᵢ = NF (presField w)`, `presHom`, `FDk`). At a
`DPlace` `p` over a `K'`-place named by a listed `bcAt w μₖ` (index `e`, through `embRKK ι R τ hτ`), there is a root
`θ` of `τ(μₖ)` (so of `μ_w` over `K`) with `res_p(r) = e·r_w(θ)`, `r_w` C4's `K`-reading at `w`. `res_coreKK` with
`Ψ` the `K'`-expansion at `bcAt w μₖ` (through `phiInf` at infinity), the residue generator from `resW_surjective`,
the uniformizer `w.unif` from `FF C` (`bcMap_vecL`, `bcMapInf_vecLK`), and GK's `res_fin_bc`/`res_inf_bc` through
`iotaBK` (their `hεK` from the expansion's constant clause through `bcMap`, `iotaBK_const`). Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open Risch.GC.C6c (RelV ld_xser_ne val_eq_of_ot ot_ofPS_one ld_inv_single_ne)
open Risch.GCInt (DPlace)
open Risch.AlgC (IrrCertSystem FactorSystem)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-! ## `bcMapInf` on coordinates, along `φ` -/

section BCInf

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]

lemma bcMapInf_iotaK (p : Polynomial K₀) :
    Risch.GK.BC.bcMapInf φ C (algebraMap (Polynomial K₀) (FF C.atInf) p) =
      algebraMap (Polynomial K) (FF (CM.mapC φ C).atInf) (p.map φ) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K₀) (RatFunc K₀) (FF C.atInf), Risch.GK.BC.bcMapInf_algebraMap,
    Risch.GK.BC.ratBC_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma bcMapInf_yvalK (u : List (Poly K₀)) :
    Risch.GK.BC.bcMapInf φ C (Risch.GC.K.yval C.atInf u) =
      Risch.GC.K.yval (CM.mapC φ C).atInf (u.map (CM.pm φ)) := by
  rw [Risch.GC.K.yval_eq_sum C.atInf u u.length le_rfl,
    Risch.GC.K.yval_eq_sum (CM.mapC φ C).atInf _ u.length (by simp), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Risch.GK.BC.bcMapInf_y, bcMapInf_iotaK, Risch.GK.BC.cbc_lget_map,
    Risch.GK.BC.ebc_toPoly_mapP]

lemma bcMapInf_bEK (B : OrderBasis K₀) (j : ℕ) :
    Risch.GK.BC.bcMapInf φ C (Risch.GC.K.bE C.atInf B j) =
      Risch.GC.K.bE (CM.mapC φ C).atInf (CM.mapB φ B) j := by
  unfold Risch.GC.K.bE
  rw [map_mul, map_inv₀, bcMapInf_yvalK, bcMapInf_iotaK]
  have h1 : (CM.mapB φ B).den = B.den.map (CM.pm φ) := rfl
  have h2 : (CM.mapB φ B).num = B.num.map (·.map (CM.pm φ)) := rfl
  rw [h1, h2, Risch.GK.BC.cbc_lget_map, Risch.GK.BC.ebc_toPoly_mapP]
  congr 3
  rw [show ([] : List (Poly K)) = List.map (CM.pm φ) [] from rfl, List.getD_map]

lemma bcMapInf_vecLK (B : OrderBasis K₀) (u : List (Poly K₀)) :
    Risch.GK.BC.bcMapInf φ C (Risch.GC.K.vecL B C.atInf u) =
      Risch.GC.K.vecL (CM.mapB φ B) (CM.mapC φ C).atInf (u.map (CM.pm φ)) := by
  unfold Risch.GC.K.vecL
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, bcMapInf_iotaK, Risch.GK.BC.cbc_lget_map,
    Risch.GK.BC.ebc_toPoly_mapP]
  congr 1
  exact bcMapInf_bEK φ C B i

end BCInf

local instance instFactMonicSRKK2 {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) :
    Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Real

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] [Differential K]
  [Fact (∀ c : K, c′ = 0)]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K')
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (CM.mapC ι inp.C).toPolyK)]
variable {B : OrderBasis K} {mc : MaxCert K} (Fs : FactorSystem K')

/-- `τ(ι(a))(θ) = a(θ)` for `τ` extending `algebraMap K Ck` along `ι`. -/
lemma eval₂_pmK (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) (a : Poly K) (θ : Ck) :
    (tp (CM.pm ι a)).eval₂ τ θ = (tp a).eval₂ (algebraMap K Ck) θ := by
  rw [CM.toPoly_pm, eval₂_map]
  congr 1
  exact RingHom.ext hτ

/-- A root of `τ(μₖ)`, `μₖ ∣ ι(μ)`, is a root of `μ` over `K`. -/
lemma root_of_factorK (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) {μ : Poly K} {μk : Poly K'}
    (hdvd : tp μk ∣ tp (CM.pm ι μ)) {θ : Ck} (hθ : (tp μk).eval₂ τ θ = 0) :
    (tp μ).eval₂ (algebraMap K Ck) θ = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (tp (CM.pm ι μ)).eval₂ τ θ = 0 := by rw [hq, Polynomial.eval₂_mul, hθ, zero_mul]
  rwa [eval₂_pmK ι τ hτ] at h1

/-- **At a listed finite `K'`-place** (over `K`). -/
theorem res_fin_coreKK (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) {Bi' : OrderBasis K'}
    {mci' : MaxCert K'} {sK : Risch.GC.K.WSuppK K' Unit}
    (hsK : Risch.GC.K.SuppFacts Fs.toIrrCert (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) Bi' mci' sK)
    (r : BElt K) (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) {π : Poly K}
    (hπ : π ∈ ((Fk K).factor r.d).map (·.1)) {w : Risch.GC.K.PlaceWK K Unit}
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc π).places) {μk : Poly K'}
    (hμk : μk ∈ Risch.GK.BC.b2_facs Fs (CM.pm ι w.μ)) {fK : Risch.GC.K.FibreWK K' Unit} (hfK : fK ∈ sK.fins)
    (hwK : Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk (Risch.GK.BC.b2_piOf ι Fs π w.α μk) ∈ fK.places)
    (v : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι inp.C)))
    (hPl : Risch.GC.K.PlaceIs (CM.mapC ι inp.C)
      (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk (Risch.GK.BC.b2_piOf ι Fs π w.α μk)) v.asIdeal)
    (τ : K' →+* Ck) (hτ : ∀ k, τ (ι k) = algebraMap K Ck k) (p : DPlace Ck L) (e : ℕ)
    (hpQ : Risch.GC.C6c.DOverG (embRKK ι R τ hτ) p (.inl v) e) :
    μk.leadingCoeff = 1 ∧ Irreducible (tp μk) ∧ ∃ θ : Ck, ((tp μk).map τ).eval θ = 0 ∧
      (tp w.μ).eval₂ (algebraMap K Ck) θ = 0 ∧ w.μ ≠ 0 ∧
      ∀ rv : Poly K, Risch.GK.C4.readFinC inp.C B r w = some rv →
        p.res (phiK R hC (BElt.val inp.C B r)) = (e : Ck) * (tp rv).eval₂ (algebraMap K Ck) θ := by
  classical
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hd : r.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmax
    (Risch.GC.K.span_eq_integralClosure inp.C B mc hB) qe.1 hlc hirr
  have pc := Risch.GK.C4.placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C B mc qe.1) hw
  have : Fact (Irreducible (tp w.μ)) := ⟨(Sk K).sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hμ0 : CM.pm ι w.μ ≠ 0 := Risch.GK.BC.b2_mapP_ne_zero ι pc.μlc
  have hdvd := Risch.GK.BC.b2_facs_dvd Fs hμ0 hμk
  have : Fact (Irreducible (tp μk)) := ⟨Risch.GK.BC.b2_facs_irr Fs hμ0 hμk⟩
  have : CharZero (AdjoinRoot (tp μk)) :=
    charZero_of_injective_algebraMap (algebraMap K' (AdjoinRoot (tp μk))).injective
  have : CharZero (AdjoinRoot (tp (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk
      (Risch.GK.BC.b2_piOf ι Fs qe.1 w.α μk)).μ)) := ‹CharZero (AdjoinRoot (tp μk))›
  have : Fact (Irreducible (tp (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk
      (Risch.GK.BC.b2_piOf ι Fs qe.1 w.α μk)).μ)) := ‹Fact (Irreducible (tp μk))›
  set ι' := iotaBK ι w.μ μk hdvd with hι'
  -- the `K'`-expansion
  obtain ⟨ε, hε, hval⟩ := hPl
  have hΨ : ∀ a, a ≠ 0 → (ε a).orderTop =
      ((-(v.valuation (FF (CM.mapC ι inp.C)) a).log : ℤ) : WithTop ℤ) :=
    fun a ha => Risch.GC.K.orderTop_eq_log hε v hval a ha
  have hΨc : ∀ c : K', ε (algebraMap K' _ c) = HahnSeries.C (algebraMap K' (AdjoinRoot (tp μk)) c) :=
    fun c => hε.2.2.2 c
  have hεx : (ε.comp (Risch.GK.BC.bcMap ι inp.C)) (xF inp.C) =
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map ι' (Risch.GC.K.xPS w)) := by
    rw [RingHom.comp_apply, Risch.GK.BC.bcMap_x]
    exact hε.1.trans (xSeries_bcAtK ι _ _ _ _ hdvd)
  have hεy : ∀ k < w.ys.length, ((ε.comp (Risch.GK.BC.bcMap ι inp.C)) (yF inp.C)).coeff (k : ℤ) =
      ι' (Risch.GC.K.ev w.μ (lget w.ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, Risch.GK.BC.bcMap_y]
    refine (hε.2.1 k (by simpa [Risch.GK.BC.PlaceWK.bcAt] using hk)).trans ?_
    show AdjoinRoot.mk _ (tp (lget (w.ys.map (CM.pm ι)) k)) = _
    rw [Risch.GK.BC.cbc_lget_map, hι', iotaBK_ev]
    rfl
  have hεK : ∀ a : K, (ε.comp (Risch.GK.BC.bcMap ι inp.C)) (algebraMap K (FF inp.C) a) =
      HahnSeries.C (ι' (algebraMap K (Risch.GC.K.Kμ w.μ) a)) := by
    intro a
    rw [RingHom.comp_apply, Risch.GK.BC.bcMap_constK, hΨc, hι', iotaBK_const]
  have hc1 : Risch.GC.K.ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev w.μ) pc.c_unit
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hxK : ε (xF (CM.mapC ι inp.C)) = algebraMap _ (LaurentSeries (AdjoinRoot (tp μk)))
      (ι' (Risch.GC.K.ev w.μ w.α)) + HahnSeries.single (w.e : ℤ) (ι' (Risch.GC.K.ev w.μ w.c)) := by
    rw [← Risch.GK.BC.bcMap_x, ← RingHom.comp_apply, hεx, Risch.GC.K.xPS, map_add, map_mul, map_pow,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, map_add, ← Risch.GC.C4.ofPS_C_mul_X_pow,
      HahnSeries.ofPowerSeries_C, Risch.GCInt.C_eq_algebraMap']
  have hx : ld (ε (xF (CM.mapC ι inp.C))) ≠ 0 := by
    rw [hxK]
    exact ld_xser_ne _ _ _ pc.e_pos ((map_ne_zero_iff ι' ι'.injective).2 hc1)
  -- the residue generator
  have pcK := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsK.fibs _ hfK)).1 _ hwK)
  obtain ⟨G0, hG0⟩ := Risch.GC.K.resW_surjective hε hsK.fin pcK (AdjoinRoot.root (tp μk))
  have hσ : ∀ z, ε z.1 = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε z) := fun z =>
    (Risch.GC.K.ofPS_sigma _ _ _ z).symm
  have hG : v.valuation (FF (CM.mapC ι inp.C)) G0.1 ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (K := FF (CM.mapC ι inp.C)) v G0
  have hGr : (ε G0.1).coeff 0 = AdjoinRoot.root (tp μk) := by
    rw [hσ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hG0
  -- the uniformizer, from `FF C`
  have hμmK : (tp μk).Monic := Risch.GC.K.monic_of_lc pcK.μlc
  have hu := Risch.GC.K.uniformizer_order hε hsK.fin hμmK
    (T := max ((Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk (Risch.GK.BC.b2_piOf ι Fs qe.1 w.α μk)).M + 1)
      ((Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk (Risch.GK.BC.b2_piOf ι Fs qe.1 w.α μk)).ys.length + 1))
    (by omega) _ pcK.unif.1 pcK.unif.2
  set z := Risch.GC.K.vecL B inp.C w.unif
  have hzK : Risch.GK.BC.bcMap ι inp.C z = (Risch.GC.K.zOC hsK.fin
      (Risch.GK.BC.PlaceWK.bcAt ι Fs.toIrrCert w μk (Risch.GK.BC.b2_piOf ι Fs qe.1 w.α μk)).unif).1 :=
    Risch.GK.BC.bcMap_vecL ι inp.C B w.unif
  have hz : v.valuation (FF (CM.mapC ι inp.C)) (Risch.GK.BC.bcMap ι inp.C z) = WithZero.exp (-1) := by
    have h1 := ot_ofPS_one hu
    rw [← hσ] at h1
    rw [hzK]
    refine val_eq_of_ot hΨ ?_ h1
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  -- the core
  have hrel : RelV (embRKK ι R τ hτ) (v.valuation (FF (CM.mapC ι inp.C))) p e := hpQ
  obtain ⟨θ, hθ, H⟩ := res_coreKK ι R τ hτ hC (v.valuation (FF (CM.mapC ι inp.C))) ε hΨ hΨc hx hG hGr hz hrel
  refine ⟨Risch.GK.BC.b2_facs_lc Fs hμ0 hμk, Risch.GK.BC.b2_facs_irr Fs hμ0 hμk, θ,
    by rw [eval_map]; exact hθ, root_of_factorK ι τ hτ hdvd hθ, fun h0 => hμm.ne_zero (by rw [h0]; rfl),
    fun rv hrv => ?_⟩
  obtain ⟨q', hq'⟩ := Risch.GK.C4.readFinC_eq inp.C B r w
  rw [hq'] at hrv
  have hread := Risch.GK.C6a.res_fin_bc hmax hd pc ι' hεK hεx hεy hrv
  have hread' : res (ε (Risch.GK.BC.bcMap ι inp.C (BElt.val inp.C B r)) * ld (ε (xF (CM.mapC ι inp.C)))) =
      ι' (Risch.GC.K.ev w.μ rv) := by
    rw [hxK, Risch.GK.GCInt.val_eq_vecL, ← div_eq_mul_inv]; exact hread
  rw [H _ _ hread', hι', iotaBK_ev]
  erw [AdjoinRoot.lift_mk]
  rw [eval₂_pmK ι τ hτ]

end Real

end Risch.GK.C6c
