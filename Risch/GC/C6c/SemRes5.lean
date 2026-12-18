import Risch.GC.C6c.SemRes4
import Risch.GC.C6a.ResDivSpec

/-!
# ADR 0065 C6c-6 (C6-4) over `Kᵢ`: the reading at a listed `K`-place is `res_p/e`, up to a conjugate

At a `DPlace` over a `K`-place `v` named by a listed base-changed witness `bcAt w μₖ` (index `e`, `DOverK`), there is
a root `θ` of `τ(μₖ)` (integral over ℚ) with `res_p(r) = e·r_w(θ)`, `r_w` C4's ℚ-reading at `w` (`res_fin_coreK`,
and `res_inf_coreK` at infinity). `res_coreK` with `Ψ` the `K`-expansion at `bcAt w μₖ` (through `phiInf` at
infinity), the residue generator from `resW_surjective`, the uniformizer `w.unif` from `FF C` (`bcMap_vecL`,
`uniformizer_order`), and C6a's `res_fin_bc`/`res_inf_bc` for the reading.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C2 Risch.GC.C4
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR5 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

lemma ld_xser_ne {K : Type} [Field K] [CharZero K] (a c : K) (e : ℕ) (he : 1 ≤ e) (hc : c ≠ 0) :
    ld (algebraMap K (LaurentSeries K) a + HahnSeries.single (e : ℤ) c) ≠ 0 := by
  rw [Risch.GC.C4.ld_xseries a c e he]
  intro h
  have h1 := congrArg (fun f : LaurentSeries K => f.coeff ((e - 1 : ℕ) : ℤ)) h
  simp only [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul_X_pow, ite_true,
    HahnSeries.coeff_zero] at h1
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hc h1

/-- An expansion seeing `V` exactly, with `ord = 1`, gives `V = exp(−1)`. -/
lemma val_eq_of_ot {F Kθ : Type} [Field F] [Field Kθ] {V : Valuation F (WithZero (Multiplicative ℤ))}
    {Ψ : F →+* LaurentSeries Kθ} (hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(V a).log : ℤ) : WithTop ℤ)) {a : F}
    (ha : a ≠ 0) (h1 : (Ψ a).orderTop = ((1 : ℤ) : WithTop ℤ)) : V a = WithZero.exp (-1) := by
  rw [hΨ a ha] at h1
  have : -(V a).log = 1 := by exact_mod_cast h1
  rw [← WithZero.exp_log ((Valuation.ne_zero_iff V).2 ha)]; congr 1; omega

/-- `X ∣ f`, `X² ∤ f`: the Laurent series of `f` has order `1`. -/
lemma ot_ofPS_one {K : Type} [Field K] {f : PowerSeries K} (h : PowerSeries.X ∣ f ∧ ¬ PowerSeries.X ^ 2 ∣ f) :
    (HahnSeries.ofPowerSeries ℤ K f).orderTop = ((1 : ℤ) : WithTop ℤ) := by
  obtain ⟨h1, h2⟩ := h
  rw [PowerSeries.X_dvd_iff] at h1
  have hc1 : PowerSeries.coeff 1 f ≠ 0 := by
    intro h0; apply h2
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h1
    · exact h0
  refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (g := 1) ?_) (ot_of_coeff fun n hn => ?_)
  · rw [show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]; exact hc1
  · have hc := PowerSeries.coeff_coe (f := f) n
    change (HahnSeries.ofPowerSeries ℤ K f).coeff n = _ at hc
    rw [hc]
    split_ifs with hneg
    · rfl
    · rw [show n.natAbs = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h1

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {B : OrderBasis} {mc : MaxCert} (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]

/-- A root of `τ(μₖ)`, `μₖ ∣ μ_w`, is integral over ℚ and a root of `μ_w`. -/
lemma root_of_factor (τ : NF P →+* Ck) {μ : PQ} (hm : (tp μ).Monic) {μk : Poly (NF P)}
    (hdvd : tp μk ∣ tp (mapP (K := NF P) μ)) {θ : Ck} (hθ : (tp μk).eval₂ τ θ = 0) :
    (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧ IsIntegral ℚ θ := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (tp (mapP (K := NF P) μ)).eval₂ τ θ = 0 := by rw [hq, Polynomial.eval₂_mul, hθ, zero_mul]
  rw [M4.P8.eval₂_mapP] at h1
  exact ⟨h1, ⟨tp μ, hm, h1⟩⟩

/-- **At a listed finite `K`-place.** -/
theorem res_fin_coreK (hC : CHyp inp.C) (hB : checkMax inp.C B mc = true) {Bi' : OrderBasis (NF P)}
    {mci' : MaxCert (NF P)} {sK : Risch.GC.K.WSuppK (NF P) Unit}
    (hsK : Risch.GC.K.SuppFacts (F P).toIrrCert (inp.C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc) Bi'
      mci' sK)
    (r : BElt) (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) {π : PQ}
    (hπ : π ∈ (factorQ r.d).map (·.1)) {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hw : w ∈ (fibreC2 F S inp.C B mc π).places) {μk : Poly (NF P)} (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    {fK : Risch.GC.K.FibreWK (NF P) Unit} (hfK : fK ∈ sK.fins)
    (hwK : PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) π w.α μk) ∈ fK.places)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF P))))
    (hPl : Risch.GC.K.PlaceIs (inp.C.baseChange (NF P)) (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) π w.α μk))
      v.asIdeal)
    (τ : NF P →+* Ck) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverK (NF P) R τ p (.inl v) e) :
    μk.leadingCoeff = 1 ∧ Irreducible (tp μk) ∧ ∃ θ : Ck, ((tp μk).map τ).eval θ = 0 ∧ IsIntegral ℚ θ ∧
      (∀ g : FF inp.C, ∃ q : (NF P)[X], p.res (phiC R hC g) = (e : Ck) * q.eval₂ τ θ) ∧
      ∀ rv : PQ, readFinC inp.C B r (ofK w) = some rv →
        p.res (phiC R hC (BElt.val inp.C B r)) = (e : Ck) * (tp rv).eval₂ (algebraMap ℚ Ck) θ := by
  classical
  have hmax : BasisFacts inp.C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hd : r.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  have hfw := checkFibre_fibreC2 F S hB (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure inp.C B mc hB) qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (fibreC2_π F S inp.C B mc qe.1) hw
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
  have : CharZero (AdjoinRoot (tp (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) qe.1 w.α μk)).μ)) :=
    ‹CharZero (AdjoinRoot (tp μk))›
  have : Fact (Irreducible (tp (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) qe.1 w.α μk)).μ)) :=
    ‹Fact (Irreducible (tp μk))›
  set ι := Risch.GC.C6a.iotaB (ofK w).μ μk hdvd' with hι
  -- the `K`-expansion
  obtain ⟨ε, hε, hval⟩ := hPl
  have hΨ : ∀ a, a ≠ 0 → (ε a).orderTop = ((-(v.valuation (FF (inp.C.baseChange (NF P))) a).log : ℤ) : WithTop ℤ) :=
    fun a ha => Risch.GC.K.orderTop_eq_log hε v hval a ha
  have hΨc : ∀ c : NF P, ε (algebraMap (NF P) _ c) = HahnSeries.C (algebraMap (NF P) _ c) := fun c => hε.2.2.2 c
  have hεx : (ε.comp (bcMap (NF P) inp.C)) (xF inp.C) = HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.map ι (xPS (ofK w))) := by
    rw [RingHom.comp_apply, bcMap_x]
    exact hε.1.trans (Risch.GC.C6a.xSeries_bcAt _ _ _ _ hdvd')
  have hεy : ∀ k < (ofK w).ys.length, ((ε.comp (bcMap (NF P) inp.C)) (yF inp.C)).coeff (k : ℤ) =
      ι (ev (ofK w).μ (lget (ofK w).ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, bcMap_y]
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
  have hxK : ε (xF (inp.C.baseChange (NF P))) = algebraMap _ (LaurentSeries (AdjoinRoot (tp μk))) (ι (ev (ofK w).μ (ofK w).α)) +
      HahnSeries.single ((ofK w).e : ℤ) (ι (ev (ofK w).μ (ofK w).c)) := by
    rw [← bcMap_x, ← RingHom.comp_apply, hεx, xPS, map_add, map_mul, map_pow, PowerSeries.map_C,
      PowerSeries.map_C, PowerSeries.map_X, map_add, ← Risch.GC.C4.ofPS_C_mul_X_pow, HahnSeries.ofPowerSeries_C,
      Risch.GCInt.C_eq_algebraMap']
  have hx : ld (ε (xF (inp.C.baseChange (NF P)))) ≠ 0 := by
    rw [hxK]
    exact ld_xser_ne _ _ _ pc.e_pos ((map_ne_zero_iff ι ι.injective).2 hc1)
  -- the residue generator
  have pcK := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hsK.fibs _ hfK)).1 _ hwK)
  obtain ⟨G0, hG0⟩ := Risch.GC.K.resW_surjective hε hsK.fin pcK (AdjoinRoot.root (tp μk))
  have hσ : ∀ z, ε z.1 = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε z) := fun z =>
    (Risch.GC.K.ofPS_sigma _ _ _ z).symm
  have hG : v.valuation (FF (inp.C.baseChange (NF P))) G0.1 ≤ 1 := HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange (NF P))) v G0
  have hGr : (ε G0.1).coeff 0 = AdjoinRoot.root (tp μk) := by
    rw [hσ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hG0
  -- the uniformizer, from `FF C`
  have hμmK : (tp μk).Monic := Risch.GC.K.monic_of_lc pcK.μlc
  have hu := Risch.GC.K.uniformizer_order hε hsK.fin hμmK (T := max ((PlaceWK.bcAt (F P).toIrrCert w μk
    (b2_piOf (F P) qe.1 w.α μk)).M + 1) ((PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) qe.1 w.α μk)).ys.length + 1))
    (by omega) _ pcK.unif.1 pcK.unif.2
  set z := Risch.GC.K.vecL B inp.C w.unif
  have hzK : bcMap (NF P) inp.C z = (Risch.GC.K.zOC hsK.fin
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) qe.1 w.α μk)).unif).1 := bcMap_vecL inp.C B w.unif
  have hz : v.valuation (FF (inp.C.baseChange (NF P))) (bcMap (NF P) inp.C z) = WithZero.exp (-1) := by
    have h1 := ot_ofPS_one hu
    rw [← hσ] at h1
    rw [hzK]
    refine val_eq_of_ot hΨ ?_ h1
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  -- the core
  have hrel : RelV (embRK (NF P) R τ) (v.valuation (FF (inp.C.baseChange (NF P)))) p e := hpQ
  obtain ⟨θ, hθ, H⟩ := res_coreK R hC τ (v.valuation (FF (inp.C.baseChange (NF P)))) ε hΨ hΨc hx hG hGr hz hrel
  refine ⟨b2_facs_lc (F P) hμ0 hμk, b2_facs_irr (F P) hμ0 hμk, θ, by rw [eval_map]; exact hθ,
    (root_of_factor P τ hμm hdvd' hθ).2, fun g => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (res (ε (bcMap (NF P) inp.C g) * ld (ε (xF (inp.C.baseChange (NF P))))))
    refine ⟨q, ?_⟩
    rw [H g _ hq.symm]
    erw [AdjoinRoot.lift_mk]
  · intro rv hrv
    obtain ⟨q', hq'⟩ := readFinC_eq inp.C B r (ofK w)
    rw [hq'] at hrv
    have hread := Risch.GC.C6a.res_fin_bc hmax hd pc ι hεx hεy hrv
    have hread' : res (ε (bcMap (NF P) inp.C (BElt.val inp.C B r)) * ld (ε (xF (inp.C.baseChange (NF P))))) =
        ι (ev (ofK w).μ rv) := by
      rw [hxK, val_eq_vecL, ← div_eq_mul_inv]; exact hread
    rw [H _ _ hread', hι, Risch.GC.C6a.iotaB_ev]
    erw [AdjoinRoot.lift_mk]
    rw [M4.P8.eval₂_mapP]

end Real

end Risch.GC.C6c
