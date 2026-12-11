import Risch.AlgC.M4.P8.ResResFinPK
import Risch.AlgC.M4.InfDeg
import Risch.AlgC.M4.P6.InfLink

/-!
# ADR 0062 P8-S1 at infinite `Kᵢ`-places

At a `DPlace` `p` over an infinite `Kᵢ`-place `w` (via `τ`, index `e`):
- `val_w(x) = exp 1` (class P over `Kᵢ`), so `ord φ(x) = −e` and P4's `res_inf_center` gives `res_p g = e·ρ(β)`,
  `β = (φ(y)/φ(x))₀`;
- `β` lies over `w` (`center_inf_K`), so through P6's link to `C_K^∞` it is `ys₀(θ)` for a root `θ` of `τ(μₖ)`, where
  `bcAt w' μₖ π∞` is the witness listing `w`; hence `res_p g = e·r_{w'}(θ)`;
- then the averaging step and the entry as at finite places.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4 Risch.NumField

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

section Center

variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- `DOverK` at any place: an element of value `< 1` has constant coefficient `0`. -/
lemma coeff_zero_of_DOverK_any (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (Q : Risch.GC.K.Place (inp.C.baseChange K)) {e : ℕ} (hD : DOverK K R τ p Q e) (z : FF (inp.C.baseChange K))
    (hz : Risch.GC.K.Place.val (inp.C.baseChange K) Q z < 1) : (p.φ (embRK K R τ z)).coeff 0 = 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero]; rfl
  have hne : Risch.GC.K.Place.val (inp.C.baseChange K) Q z ≠ 0 := by
    cases Q with
    | inl v => exact (Valuation.ne_zero_iff _).2 hz0
    | inr w => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hz0)
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [hD.2 z (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) Q z)) hz0 (by rw [neg_neg, WithZero.exp_log hne])]
  have hl : WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) Q z) ≤ -1 := by
    have : WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) Q z) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hz
    omega
  have : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  nlinarith

lemma classPShape_bc (hC : ClassPShape inp.C) : ClassPShape (inp.C.baseChange K) := by
  rw [baseChange_eq_curveMap]; exact classPShape_curveMap _ _ hC

lemma topSep_bc (hsq : (topF inp.C.n inp.C.toPoly).Separable) :
    (topF (inp.C.baseChange K).n (inp.C.baseChange K).toPoly).Separable := by
  rw [baseChange_eq_curveMap]; exact topSep_curveMap _ _ hsq

/-- **At an infinite `K`-place:** `ord φ(x) = −e`, `res_p g = e·ρ(β)`, and `β = (φ(y)/φ(x))₀` lies over the place. -/
theorem center_inf_K (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) {e : ℕ} (hD : DOverK K R τ p (.inr w) e) :
    ∃ β : Ck, OverPlσP τ (inp.C.baseChange K) (.inr w) (.inr β) ∧ p.res R.gVal = (e : Ck) * rhoEvP inp β := by
  classical
  obtain ⟨hCs, hsq, -⟩ := id hC
  have hxv := val_xF_inf (inp.C.baseChange K) (classPShape_bc K hCs) (topSep_bc K hsq) w
  rw [show WithZero.exp (1 : ℤ) = WithZero.exp (-(-1 : ℤ)) by norm_num] at hxv
  have hx0 : xF (inp.C.baseChange K) ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hord := hD.2 _ _ hx0 hxv
  have hxR : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  rw [hxR] at hord
  have hX0 : p.φ R.x ≠ 0 := by
    rw [← hxR]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
  have he1 := hD.1
  have hx : (p.φ R.x).orderTop = ((-(e : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0, hord]; simp
  obtain ⟨β, hβ, hY, hc, hres⟩ := res_inf_center hC hd R p (e := e) (by exact_mod_cast he1) hx
  refine ⟨β, ⟨?_, fun P hPv => ?_⟩, by exact_mod_cast hres⟩
  · rw [Risch.GC.toPoly_baseChange, Polynomial.map_map, mapRingHom_comp,
      RingHom.ext_rat (τ.comp (Rat.castHom K)) (algebraMap ℚ Ck), topF_mapP]
    exact hβ
  · have h0 := coeff_zero_of_DOverK_any K R τ p _ hD _ hPv
    have hφ : p.φ (embRK K R τ (Polynomial.aeval (yF (inp.C.baseChange K) / xF (inp.C.baseChange K)) P)) =
        P.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ R.y * (p.φ R.x)⁻¹) := by
      rw [aeval_def, show p.φ (embRK K R τ (P.eval₂ (algebraMap K (FF (inp.C.baseChange K)))
          (yF (inp.C.baseChange K) / xF (inp.C.baseChange K)))) =
          (p.φ.comp (embRK K R τ)) (P.eval₂ (algebraMap K (FF (inp.C.baseChange K)))
          (yF (inp.C.baseChange K) / xF (inp.C.baseChange K))) from rfl, Polynomial.hom_eval₂]
      congr 1
      · refine RingHom.ext fun c => ?_
        simp only [RingHom.comp_apply]
        rw [IsScalarTower.algebraMap_apply K K[X] (FF (inp.C.baseChange K)), Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, embRK_C, p.φ_C]
      · simp only [RingHom.comp_apply]
        rw [map_div₀, embRK_y, hxR, map_div₀, div_eq_mul_inv]
    rw [hφ, (Risch.AlgC.M1.coeff_zero_eval₂ τ _ hY P).2, ← hc] at h0
    exact h0

end Center

section Thm

variable (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (i N : ℕ)
  [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]

/-- **P8-S1 at infinite `Kᵢ`-places.** -/
theorem res_resDivPK_inf (hC : ClassP inp.C) (hd : inp.den ≠ 0) (k : ℕ)
    (hk : k < ((resFactorsP inp).getD i 0).natDegree) (R : AlgReal inp Ck L) (τ : NF (resFieldP inp i) →+* Ck)
    (p : DPlace Ck L) (w : Risch.GC.K.InfPlace (inp.C.baseChange (NF (resFieldP inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (resFieldP inp i)) R τ p (.inr w) e) :
    ∃ a : NF (resFieldP inp i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
      ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) a k =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F S₀ inp i N).2.1
          ((resDivPK F S₀ inp i N).2.2.getD k default) (.inr w) : ℚ) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S₀ inp hCs hsq hsm N
  have hsK := suppFacts_supportPK F (resFieldP inp i) S₀ inp hC N
  have hmK := resDivPK_checkMults F S₀ inp i N k hk
  rw [resDivPK_s] at hmK ⊢
  have hCsK := classPShape_bc (NF (resFieldP inp i)) hCs
  have hsqK := topSep_bc (NF (resFieldP inp i)) hsq
  have hsmK : SmoothProjP (inp.C.baseChange (NF (resFieldP inp i))).n
      ((inp.C.baseChange (NF (resFieldP inp i))).toPoly.map
        (mapRingHom (algebraMap (NF (resFieldP inp i)) (AlgebraicClosure (NF (resFieldP inp i)))))) := by
    have h := smoothProjP_curveMap (algebraMap ℚ (NF (resFieldP inp i))) inp.C hC
    rwa [← baseChange_eq_curveMap] at h
  haveI : Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).atInf.toPolyK) :=
    ⟨Risch.GC.K.irreducible_atInf _⟩
  have hsmI := smoothProjP_atInf _ hCsK hsqK hsmK
  have hcastK : Rat.castHom (NF (resFieldP inp i)) = algebraMap ℚ (NF (resFieldP inp i)) := RingHom.ext_rat _ _
  -- the listing witness and its entry
  obtain ⟨j, hj, hpl⟩ := Risch.GC.K.inf_listed_of _ hsK w
  rw [Risch.GC.K.wdivFun_inr_of _ hsK hmK j hj w hpl]
  have hjt : j < (tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf
      (supportPK F (resFieldP inp i) S₀ inp N).inf.π).length := by
    have := hj; rw [supportPK_inf_places, List.length_map] at this; exact this
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = (tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf
      (supportPK F (resFieldP inp i) S₀ inp N).inf.π)[j] := ⟨_, rfl⟩
  have hprm : pr ∈ tPK (F (resFieldP inp i)) (supportP F S₀ inp N).inf
      (supportPK F (resFieldP inp i) S₀ inp N).inf.π := hpr ▸ List.getElem_mem hjt
  obtain ⟨hw, hμk, -⟩ := mem_tPK hprm
  have hX : (supportPK F (resFieldP inp i) S₀ inp N).inf.places[j] =
      PlaceWK.bcAt (F (resFieldP inp i)).toIrrCert pr.1 pr.2 (supportPK F (resFieldP inp i) S₀ inp N).inf.π := by
    simp only [List.getElem_of_eq (supportPK_inf_places F S₀ inp i N) hj, List.getElem_map, hpr]
  have hent : ((((resDivPK F S₀ inp i N).2.2.getD k default).inf.getD j 0 : ℤ) : ℚ) =
      ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) (avgInfP inp i pr.1 pr.2) k := by
    rw [resDivPK_mults_inf F S₀ inp i N k hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjt),
      List.getElem_map, ← hpr, mul_comm ((resDivPK F S₀ inp i N).1 : ℚ)]
    exact M4.P7.num_mul_of_den_dvd _ _ (resDivPK_den_inf F S₀ inp i N hprm hk)
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hsK.fibInf).1 _ (List.getElem_mem hj))
  rw [hX] at pc hpl
  -- the center and its root
  obtain ⟨β, hover, hres⟩ := center_inf_K _ hC hd R τ p w hpQ
  have hover' := (overPlσP_inf_iff_P τ _ hCsK hsqK w β).1 hover
  obtain ⟨θ, hθ, -, hβθ⟩ := (overPlσP_iff_root τ _ hsmI _ _ hsK.inf _ _ pc w.1 hpl 0 β).1 hover'
  change (tp pr.2).eval₂ τ θ = 0 at hθ
  change β = (tp (lget (pr.1.ys.map mapP) 0)).eval₂ τ θ at hβθ
  rw [lget_map_mapP, eval₂_mapP] at hβθ
  have pcQ := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hsF.fibInf).1 pr.1 hw)
  have hwm : (tp pr.1.μ).Monic := Risch.GC.K.monic_of_lc pcQ.μlc
  have hne := b2_mapP_ne_zero (K := NF (resFieldP inp i)) pcQ.μlc
  have hμ : tp pr.2 ∣ (tp pr.1.μ).map (algebraMap ℚ (NF (resFieldP inp i))) := by
    have := b2_facs_dvd _ hne hμk; rwa [ebc_toPoly_mapP, hcastK] at this
  have hθw : (tp pr.1.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := by
    have := eval₂_zero_of_dvd τ hμ θ hθ
    rwa [eval₂_map, RingHom.ext_rat (τ.comp (algebraMap ℚ _)) (algebraMap ℚ Ck)] at this
  have hres' : p.res R.gVal = (e : Ck) * (tp (resPolyInfP inp pr.1)).eval₂ (algebraMap ℚ Ck) θ := by
    rw [hres, resPolyInfP, eval_modByMonic_root _ _ hwm θ hθw, eval_rhoList, ← hβθ]
  refine ⟨(e : NF (resFieldP inp i)) * avgInfP inp i pr.1 pr.2, ?_, ?_⟩
  · rw [hres']
    exact avg_step (resFieldP inp i) τ pr.2 (b2_facs_lc _ hne hμk) (b2_facs_irr _ hne hμk) θ
      (by rw [eval_map]; exact hθ) ⟨_, hwm, hθw⟩ _ e
  · rw [hent, show ((e : ℕ) : NF (resFieldP inp i)) = ((e : ℚ) : NF (resFieldP inp i)) by push_cast; rfl,
      crdK_ratMul]
    ring

end Thm

end Risch.AlgC.M4.P8
