import Risch.GC.C6c.SemRes1
import Risch.GC.C6c.SemDefs
import Risch.GC.C6a.ReadBC

/-!
# ADR 0065 C6c-6 (C6-4) over ℚ: a listed place's reading is `res_p/e` at every `DPlace` over it

At a `DPlace` `p` over the place `Q` of `C` (index `e`, `DOverC`) that a listed witness `w` names (`PlaceIs`), with
rational reading `q` at `w`: `res_p(r) = e·q` (`res_fin_core`, `res_inf_core`). Route (`SemRes1.lean`):
* G2's expansion `ε` at `w` and a root `θ` of `μ_w` give the witnessed place `p₂` (GI's `exists_witnessedPlace`),
  whose residue is the reading (GI5's `res_fin_read`/`res_inf_read`), and which sees `Q` with index `1`
  (`orderTop_eq_log`);
* `res_red` on `Q`'s valuation and a uniformizer gives one `b ∈ FF C` with `res_p = e·b_p(0)` and `res_{p₂} = b_{p₂}(0)`;
* `b_{p₂}(0) = q` is rational, so `coeff0_match` against the constant `q` gives `b_p(0) = q`.
At a finite place not containing `r.d`, `r` and `x` are regular and `res_p(r) = 0` (`res_fin_unlisted`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C2 Risch.GC.C4
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR2 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-! ## Generic helpers -/

lemma lmap_ne_zero {K R : Type*} [Field K] [Field R] (ρ : K →+* R) {f : LaurentSeries K} (hf : f ≠ 0) :
    lmap ρ f ≠ 0 := by
  intro h
  apply coeff_order_ne hf
  have := congrArg (fun g : LaurentSeries R => g.coeff f.order) h
  simp only [lmap_coeff, HahnSeries.coeff_zero] at this
  exact (map_eq_zero_iff ρ ρ.injective).1 this

lemma order_lmap {K R : Type*} [Field K] [Field R] (ρ : K →+* R) {f : LaurentSeries K} (hf : f ≠ 0) :
    (lmap ρ f).order = f.order := by
  have hne := lmap_ne_zero ρ hf
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
  · rw [lmap_coeff]; exact (map_ne_zero_iff ρ ρ.injective).2 (coeff_order_ne hf)
  · have h1 : ((f.order : ℤ) : WithTop ℤ) ≤ (lmap ρ f).orderTop := ot_of_coeff fun n hn => by
      rw [lmap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hn, map_zero]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
    exact_mod_cast h1

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF inp.C)

/-- M1's `embR` is GI's `toFF` of the realization (`phiC`). -/
lemma embR_eq_phiC (hC : CHyp inp.C) : M1.embR R = phiC R hC :=
  ffHom_ext (by rw [M1.embR_x, Risch.GC.K.xF_eq_algebraMap, phiC_alg, aeval_X]) (by rw [M1.embR_y, phiC_yF])

lemma phiC_rat (hC : CHyp inp.C) (q : ℚ) : phiC R hC (algebraMap ℚ (FF inp.C) q) = algebraMap Ck L (q : Ck) := by
  rw [eq_ratCast (algebraMap ℚ (FF inp.C)), map_ratCast, map_ratCast]

/-- A `DOverC` place is related to `Q`'s valuation through `phiC`. -/
lemma relV_of_DOverC (hC : CHyp inp.C) {p : DPlace Ck L} {Q : Risch.GC.K.Place inp.C} {e : ℕ}
    (h : DOverC R p Q e) {V : Valuation (FF inp.C) (WithZero (Multiplicative ℤ))}
    (hV : ∀ a, V a = Risch.GC.K.Place.val inp.C Q a) : RelV (phiC R hC) V p e := by
  refine ⟨h.1, fun a j ha hv => ?_⟩
  rw [← embR_eq_phiC R hC]; exact h.2 a j ha (by rw [← hV]; exact hv)

/-- `p₂` through `lmap ρ ∘ Ψ`, where `Ψ` sees `V` exactly, is related to `V` with index `1`. -/
lemma relV_through {F K : Type} [Field F] [Field K] {E : F →+* L} {V : Valuation F (WithZero (Multiplicative ℤ))}
    {Ψ : F →+* LaurentSeries K} (hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(V a).log : ℤ) : WithTop ℤ))
    (ρ : K →+* Ck) {p₂ : DPlace Ck L} (hp₂ : p₂.φ.comp E = (lmap ρ).comp Ψ) : RelV E V p₂ 1 := by
  refine ⟨le_rfl, fun a j ha hv => ?_⟩
  have h1 : p₂.φ (E a) = lmap ρ (Ψ a) := RingHom.congr_fun hp₂ a
  have hΨ0 : Ψ a ≠ 0 := (_root_.map_ne_zero _).2 ha
  rw [h1, order_lmap ρ hΨ0]
  have h2 := hΨ a ha
  rw [hv, WithZero.log_exp, neg_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hΨ0] at h2
  rw [Nat.cast_one, one_mul]; exact_mod_cast h2

/-- **The rational matching.** If `res_p = e·b_p(0)`, `res_{p₂} = b_{p₂}(0)` and `res_{p₂} = q ∈ ℚ`, then
`res_p = e·q`. -/
lemma res_of_match (hC : CHyp inp.C) {V : Valuation (FF inp.C) (WithZero (Multiplicative ℤ))} {p p₂ : DPlace Ck L}
    {e : ℕ} (h : RelV (phiC R hC) V p e) (h₂ : RelV (phiC R hC) V p₂ 1) {b : FF inp.C} (hb : V b ≤ 1) {g : FF inp.C}
    (hres : p.res (phiC R hC g) = (e : Ck) * (p.φ (phiC R hC b)).coeff 0)
    (hres₂ : p₂.res (phiC R hC g) = (1 : ℕ) * (p₂.φ (phiC R hC b)).coeff 0) (q : ℚ)
    (hq : p₂.res (phiC R hC g) = (q : Ck)) : p.res (phiC R hC g) = (e : Ck) * (q : Ck) := by
  have hqv : V (algebraMap ℚ (FF inp.C) q) ≤ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, map_zero, map_zero]; exact zero_le
    refine h.val_le_one ((_root_.map_ne_zero _).2 hq0) ?_
    rw [phiC_rat, p.φ_C, HahnSeries.order_C]; have := h.1; omega
  have hc : (p₂.φ (phiC R hC b)).coeff 0 = (p₂.φ (phiC R hC (algebraMap ℚ (FF inp.C) q))).coeff 0 := by
    rw [phiC_rat, p₂.φ_C, HahnSeries.C_apply, HahnSeries.coeff_single_same, ← hq, hres₂, Nat.cast_one, one_mul]
  have := coeff0_match h h₂ hb hqv hc
  rw [hres, this, phiC_rat, p.φ_C, HahnSeries.C_apply, HahnSeries.coeff_single_same]

/-! ## Finite places -/

variable {B : OrderBasis} {mc : MaxCert}

/-- **At a listed finite place.** -/
theorem res_fin_core (hC : CHyp inp.C) (hB : checkMax inp.C B mc = true) (r : BElt)
    (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) {π : PQ} (hπ : π ∈ (factorQ r.d).map (·.1))
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)} (hw : w ∈ (fibreC2 F S inp.C B mc π).places)
    (v : HeightOneSpectrum (Risch.GC.K.OC inp.C)) (hPl : Risch.GC.K.PlaceIs inp.C w v.asIdeal) (q : ℚ)
    (hq : readFinC inp.C B r (ofK w) = some (pC q)) (p : DPlace Ck L) (e : ℕ) (hpQ : DOverC R p (.inl v) e) :
    p.res (phiC R hC (BElt.val inp.C B r)) = (e : Ck) * (q : Ck) := by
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
  have : Fact (Irreducible (tp w.μ)) := ‹Fact (Irreducible (tp (ofK w).μ))›
  obtain ⟨ε, hε, hval⟩ := hPl
  have hε' : IsExpansion inp.C (ofK w) (RingEquiv.refl _) ε := ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hc1 : ev (ofK w).μ (ofK w).c ≠ 0 := by
    intro h0
    have := congrArg (ev (ofK w).μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap ℚ Ck) (tp w.μ)
    (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible (tp w.μ))).ne'
  have : Fact (Irreducible (M1.gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  obtain ⟨p₂, hp₂⟩ := GReal.exists_witnessedPlace (toGC R hC) (w := ofK w) ε hε' hc1 pc.e_pos θ hθ
  obtain ⟨q', hq'⟩ := readFinC_eq inp.C B r (ofK w)
  rw [hq'] at hq
  have hres₂ := GReal.res_fin_read (toGC R hC) (checkMaxAt_of_checkMax hB) hd pc hε' hq θ hθ p₂ hp₂
  rw [← GReal.toFF_val] at hres₂
  change p₂.res (phiC R hC (BElt.val inp.C B r)) = _ at hres₂
  rw [Risch.GC.C4.tp_pC, Polynomial.eval₂_C] at hres₂
  -- the two places, related to `v`
  set V := v.valuation (FF inp.C)
  have h : RelV (phiC R hC) V p e := relV_of_DOverC R hC hpQ (fun a => rfl)
  have h₂ : RelV (phiC R hC) V p₂ 1 :=
    relV_through (fun a ha => Risch.GC.K.orderTop_eq_log hε v hval a ha) _ hp₂
  obtain ⟨z, hz⟩ := v.valuation_exists_uniformizer (FF inp.C)
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiC_deriv R hC a) hz h (BElt.val inp.C B r)
  exact res_of_match R hC h h₂ hb (hres p e h) (hres p₂ 1 h₂) q hres₂

/-- **At a finite place not containing `r.d`:** `r` and `x` are regular there, so `res_p(r) = 0`. -/
theorem res_fin_unlisted (hC : CHyp inp.C) (hB : checkMax inp.C B mc = true) (r : BElt)
    (v : HeightOneSpectrum (Risch.GC.K.OC inp.C))
    (hv : algebraMap (Polynomial ℚ) (Risch.GC.K.OC inp.C) (tp r.d) ∉ v.asIdeal) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverC R p (.inl v) e) : p.res (phiC R hC (BElt.val inp.C B r)) = 0 := by
  have hmax : Risch.GC.K.BasisFacts inp.C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  set V := v.valuation (FF inp.C)
  have h : RelV (phiC R hC) V p e := relV_of_DOverC R hC hpQ (fun a => rfl)
  have hO : ∀ a : Risch.GC.K.OC inp.C, V (algebraMap _ (FF inp.C) a) ≤ 1 := fun a =>
    HeightOneSpectrum.valuation_le_one (K := FF inp.C) v a
  have hι : ∀ q : Polynomial ℚ, ιA q = algebraMap (Risch.GC.K.OC inp.C) (FF inp.C)
      (algebraMap (Polynomial ℚ) (Risch.GC.K.OC inp.C) q) := fun q =>
    IsScalarTower.algebraMap_apply _ _ _ q
  have hd1 : V (ιA (tp r.d)) = 1 := by
    rw [hι]
    refine le_antisymm (hO _) (not_lt.1 fun hlt => hv ?_)
    exact (v.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt
  have hg : V (BElt.val inp.C B r) ≤ 1 := by
    rw [val_eq_vecL, Valuation.map_mul, Valuation.map_inv, hd1, inv_one, mul_one]
    exact hO (Risch.GC.K.zOC hmax r.c)
  have hx : V (xF inp.C) ≤ 1 := by
    rw [Risch.GC.K.xF_eq_algebraMap, hι]; exact hO _
  have hpx : p.φ R.x = p.φ (phiC R hC (xF inp.C)) := by
    rw [Risch.GC.K.xF_eq_algebraMap, phiC_alg, aeval_X]
  rw [DPlace.res, M1.DPlace.w_eq R p, hpx]
  exact res_mul_of_ot (h.ot_nonneg hg) (ot_ld_of_ot (h.ot_nonneg hx))

/-! ## Places at infinity -/

/-- **At a place at infinity** (every one is listed, C2's fibre over `x` on `C.atInf`). -/
theorem res_inf_core (hC : CHyp inp.C) (hB : checkMax inp.C B mc = true) {Bi : OrderBasis} {mci : MaxCert}
    (hBi : checkMax inp.C.atInf Bi mci = true) (r : BElt) (hd : r.d ≠ 0)
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hw : w ∈ (fibreC2 F S inp.C.atInf Bi mci pX).places) (w' : Risch.GC.K.InfPlace inp.C)
    (hPl : Risch.GC.K.PlaceIs inp.C.atInf w w'.1.asIdeal) (q : ℚ) (hq : readInfC inp.C B r (ofK w) = some (pC q))
    (p : DPlace Ck L) (e : ℕ) (hpQ : DOverC R p (.inr w') e) :
    p.res (phiC R hC (BElt.val inp.C B r)) = (e : Ck) * (q : Ck) := by
  classical
  have : Fact (Irreducible (M1.gin inp).C.toPolyK) := (inferInstance : Fact (Irreducible inp.C.toPolyK))
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hC.hl (Fact.out)⟩
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have pc := placeCheck_ofK hfw (fibreC2_π F S inp.C.atInf Bi mci pX) hw
  have : Fact (Irreducible (tp (ofK w).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have : Fact (Irreducible (tp w.μ)) := ‹Fact (Irreducible (tp (ofK w).μ))›
  obtain ⟨ε, hε, hval⟩ := hPl
  have hcw := checkPlaceK_of_fibre hfw (fibreC2_π F S inp.C.atInf Bi mci pX) hw
  have pc1 := placeCheck_liftInfC (B := B) (R := r) hcw
  have : Fact (Irreducible (tp (liftInfC inp.C B r (ofK w)).μ)) := ‹Fact (Irreducible (tp (ofK w).μ))›
  have hε' : IsExpansion inp.C.atInf (liftInfC inp.C B r (ofK w)) (RingEquiv.refl _) ε :=
    isExpansion_liftInfC hcw hε
  obtain ⟨q', hq'⟩ := readInfC_eq inp.C B r (ofK w)
  rw [hq'] at hq
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hc1 : ev (ofK w).μ (ofK w).c ≠ 0 := by
    intro h0
    have := congrArg (ev (ofK w).μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap ℚ Ck) (tp w.μ)
    (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible (tp w.μ))).ne'
  obtain ⟨p₂, hp₂⟩ := GReal.exists_witnessedPlaceInf (toGC R hC) (w := liftInfC inp.C B r (ofK w)) ε hε' hc1 pc1.e_pos θ hθ
  have hres₂ := GReal.res_inf_read (toGC R hC) (checkMaxAt_of_checkMax hB) (show 0 < inp.C.n by have := hC.hn; omega) hd pc1 hε'
    (q := q') (v := pC q) hq θ hθ p₂ hp₂
  rw [← GReal.toFF_val] at hres₂
  change p₂.res (phiC R hC (BElt.val inp.C B r)) = _ at hres₂
  rw [Risch.GC.C4.tp_pC, Polynomial.eval₂_C] at hres₂
  -- the two places, related to `w'`
  set V := (w'.1.valuation (FF inp.C.atInf)).comap (Risch.GC.K.phiInf inp.C).toRingHom
  have hV : ∀ a, V a = Risch.GC.K.Place.val inp.C (.inr w') a := fun a => rfl
  have h : RelV (phiC R hC) V p e := relV_of_DOverC R hC hpQ hV
  have hp₂' : p₂.φ.comp (phiC R hC) = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp
      (ε.comp (Risch.GC.K.phiInf inp.C).toRingHom) := by
    rw [Risch.K0.Wrap.phiInf_eq]; exact hp₂
  have h₂ : RelV (phiC R hC) V p₂ 1 := relV_through (fun a ha => by
      rw [RingHom.comp_apply]
      exact Risch.GC.K.orderTop_eq_log hε w'.1 hval _ ((_root_.map_ne_zero _).2 ha)) _ hp₂'
  obtain ⟨z', hz'⟩ := w'.1.valuation_exists_uniformizer (FF inp.C.atInf)
  have hz : V ((Risch.GC.K.phiInf inp.C).symm z') = WithZero.exp (-1) := by
    rw [hV]; show w'.1.valuation (FF inp.C.atInf) _ = _; rw [RingEquiv.apply_symm_apply, hz']
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiC_deriv R hC a) hz h (BElt.val inp.C B r)
  exact res_of_match R hC h h₂ hb (hres p e h) (hres p₂ 1 h₂) q hres₂

end Real

end Risch.GC.C6c
