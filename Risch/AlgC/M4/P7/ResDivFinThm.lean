import Risch.AlgC.M4.P7.ResFinP
import Risch.AlgC.M4.P7.BasePtP

/-!
# ADR 0062 P7-S5 (D): the residue divisor's identity at finite places

`resDivP_fin`: at a `DPlace` `p` over a finite place `v` with index `k`, `m · res_p(g dx) = k · mD(v)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P3

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]

lemma evalAt_bivL_map {T : Type} [Field T] (τ : ℚ →+* T) (G : List PQ) (ξ η : T) :
    evalAt ((Risch.AlgC.M4.P2.bivL G).map (mapRingHom τ)) ξ η =
      ∑ i ∈ Finset.range G.length, (tp (G.getD i 0)).eval₂ τ ξ * η ^ i := by
  rw [Risch.AlgC.M4.P2.bivL, Polynomial.map_sum, evalAt, Polynomial.map_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X, coe_evalRingHom,
    coe_mapRingHom, eval_map]

/-- `a(α_w, y₀_w)` at a root `θ` is `a(α_w(θ), y₀_w(θ))`. -/
lemma eval_aList (inp : AlgInput) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (α y : PQ) (θ : Ck) :
    (tp (evalPtK (aListP inp) α y)).eval₂ (algebraMap ℚ Ck) θ =
      aEvalP inp ((tp α).eval₂ (algebraMap ℚ Ck) θ) ((tp y).eval₂ (algebraMap ℚ Ck) θ) := by
  rw [eval₂_evalPtK, evalAt_bivL_map, aEvalP, aEval]
  have hlen : (aListP inp).length = inp.C.n := by simp [aListP, aCoords]
  rw [hlen]
  rfl

/-- `q·m` is an integer when `q.den ∣ m`. -/
lemma num_mul_of_den_dvd (q : ℚ) (m : ℕ) (h : q.den ∣ m) : (((q * m).num : ℤ) : ℚ) = q * m := by
  obtain ⟨c, rfl⟩ := h
  have : q * ((q.den * c : ℕ) : ℚ) = ((q.num * c : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this, Rat.num_intCast]

lemma resDivP_fin_entry (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) (i : ℕ)
    (hi : i < (supportP F S inp N).fins.length) (j : ℕ) (hj : j < ((supportP F S inp N).fins[i]).places.length) :
    (((resDivP F S inp N).2.2.fin.getD i []).getD j 0 : ℚ) =
      ((((supportP F S inp N).fins[i]).places[j]).e : ℚ) * resReadFinP inp (((supportP F S inp N).fins[i]).places[j]) *
        (resDivP F S inp N).1 := by
  have hmem : ((((supportP F S inp N).fins[i]).places[j]).e : ℚ) *
      resReadFinP inp (((supportP F S inp N).fins[i]).places[j]) ∈
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) := by
    refine List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩)
    exact List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩
  have hdvd := den_dvd_denLcmL _ hmem
  have hm1 : (resDivP F S inp N).1 = denLcmL
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) := rfl
  rw [hm1, ← num_mul_of_den_dvd _ _ hdvd]
  simp [resDivP, List.getD_eq_getElem?_getD, hi, hj]

section Main

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma algebraMap_polyQ_FF (q : ℚ[X]) :
    algebraMap ℚ[X] (FF inp.C) q = algebraMap (OC inp.C) (FF inp.C) (algebraMap ℚ[X] (OC inp.C) q) := by
  rw [← IsScalarTower.algebraMap_apply]

/-- **A place contains `q(x)` when `q` vanishes at the center.** -/
lemma mem_of_root (R : AlgReal inp Ck L) (p : DPlace Ck L) {v : HeightOneSpectrum (OC inp.C)} {k : ℕ}
    (hP : DOver R p (.inl v) k) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) (q : ℚ[X]) (hq0 : q ≠ 0)
    (hroot : q.eval₂ (algebraMap ℚ Ck) ((p.φ R.x).coeff 0) = 0) : algebraMap ℚ[X] (OC inp.C) q ∈ v.asIdeal := by
  have hφ := phi_poly_x R p hx q
  rw [hroot] at hφ
  have hr0 : algebraMap ℚ[X] (OC inp.C) q ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC inp.C))).2 hq0
  have hz0 : algebraMap ℚ[X] (FF inp.C) q ≠ 0 := by
    rw [algebraMap_polyQ_FF]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (OC inp.C) (FF inp.C))).2 hr0
  rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hle := v.intValuation_le_one (algebraMap ℚ[X] (OC inp.C) q)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hval : Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) q) = WithZero.exp (-(0 : ℤ)) := by
    show v.valuation (FF inp.C) _ = _
    rw [algebraMap_polyQ_FF, HeightOneSpectrum.valuation_of_algebraMap, heq, neg_zero, WithZero.exp_zero]
  have hord := hP.2 _ 0 hz0 hval
  rw [mul_zero] at hord
  have hne : p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q)) ≠ 0 :=
    (map_ne_zero_iff _ (p.φ.comp (embR R)).injective).2 hz0
  have h0 : (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q))).coeff (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q))).order
      ≠ 0 := fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)
  rw [hord] at h0
  exact h0 hφ.2

/-- `φ(π(x)) = (π mapped)(φ(x))` (`eval₂ C`). -/
lemma phi_poly_eq (R : AlgReal inp Ck L) (p : DPlace Ck L) (q : ℚ[X]) :
    p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q)) = (q.map (algebraMap ℚ Ck)).eval₂ HahnSeries.C (p.φ R.x) := by
  rw [embR_ιA, aeval_def, Polynomial.hom_eval₂, eval₂_map]
  congr 1
  exact RingHom.ext_rat _ _

/-- **P7-S5 at finite places.** -/
theorem resDivP_fin (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (hrat : RationalResidues inp) (N : ℕ) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (v : HeightOneSpectrum (OC inp.C)) (k : ℕ) (hP : DOver R p (.inl v) k) :
    ((resDivP F S inp N).1 : Ck) * p.res R.gVal =
      (k : Ck) * (Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 (.inl v) : Ck) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  have hn : 1 ≤ inp.C.n := by have := hCs.1; omega
  set τ := algebraMap ℚ Ck with hτ
  obtain ⟨hx, hy, hover⟩ := center_over_fin R p hP
  set α := (p.φ R.x).coeff 0 with hα
  set β := (p.φ R.y).coeff 0 with hβ
  set V := (hermP inp.C (gP inp)).r.d with hVdef
  have hVm : (tp V).Monic := hermV_monic inp.C hC inp.den hd
  have hV0 : V ≠ 0 := fun h => hVm.ne_zero (by rw [h, CPolynomial.toPoly_zero])
  obtain ⟨mp, hmp1, hmpo, -⟩ := (res_root_P hC hd R p).1 hx
  have hres := res_g_fin R hC hd p hx hmp1 hmpo
  have hm := checkMults_resDivP F S inp N
  by_cases hVα : ((tp V).map τ).eval α = 0
  · -- the place is listed
    obtain ⟨π, hπmem, hπα⟩ := root_factorQ V hV0 α hVα
    obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 hπmem
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hπe
    have hi' : i < (supportP F S inp N).fins.length := by simpa [supportP] using hi
    have hfwi : (supportP F S inp N).fins[i] = fibreP F S inp.C πe.1 N := by
      have h1 : (supportP F S inp N).fins = (factorQ V).map fun πe => fibreP F S inp.C πe.1 N := rfl
      simp only [h1, List.getElem_map, hie]
    have hπfw : ((supportP F S inp N).fins[i]).π = πe.1 := by rw [hfwi, fibreP_π]
    obtain ⟨-, hπirr, -⟩ := (factorQ_spec V hV0).2.2 πe hπe
    have hπ0 : tp πe.1 ≠ 0 := hπirr.ne_zero
    have hmemv : algebraMap ℚ[X] (OC inp.C) (tp ((supportP F S inp N).fins[i]).π) ∈ v.asIdeal := by
      rw [hπfw]
      exact mem_of_root R p hP hx _ hπ0 (by rw [← eval_map]; exact hπα)
    obtain ⟨j, hj, hpl⟩ := listed_P F S inp hC N i hi' v hmemv
    have hfwmem : ((supportP F S inp N).fins[i]) ∈ (supportP F S inp N).fins := List.getElem_mem hi'
    have hwmem : (((supportP F S inp N).fins[i]).places[j]) ∈ ((supportP F S inp N).fins[i]).places := List.getElem_mem hj
    have pc : Risch.GC.K.PlaceCheck S inp.C (powBK inp.C.n) ((supportP F S inp N).fins[i]).π (((supportP F S inp N).fins[i]).places[j]) :=
      Risch.GC.K.placeCheck_of (S := S) (C := inp.C) (B := powBK inp.C.n) (π := ((supportP F S inp N).fins[i]).π) (w := (((supportP F S inp N).fins[i]).places[j]))
        ((Risch.GC.K.checkFibre_spec (hsF.fibs ((supportP F S inp N).fins[i]) hfwmem)).1 (((supportP F S inp N).fins[i]).places[j]) hwmem)
    obtain ⟨θ, hθ, hαθ, hβθ⟩ := (overPlσP_iff_root τ inp.C hsm (powBK inp.C.n) (mcPowP inp.C) hsF.fin
      ((supportP F S inp N).fins[i]).π (((supportP F S inp N).fins[i]).places[j]) pc v hpl α β).1 hover
    -- the multiplicity `mp = k·e_w`
    have hval := val_pi_pc inp.C (powBK inp.C.n) ((supportP F S inp N).fins[i]).π (((supportP F S inp N).fins[i]).places[j]) pc v hpl
    rw [Risch.K0.Wrap.placeVal_eq] at hval
    have hz0 : algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (tp ((supportP F S inp N).fins[i]).π)) ≠ 0 := by
      rw [← IsScalarTower.algebraMap_apply, algebraMap_polyQ_FF]
      refine (map_ne_zero_iff _ (IsFractionRing.injective (OC inp.C) (FF inp.C))).2 ?_
      refine (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC inp.C))).2 ?_
      rw [hπfw]; exact hπ0
    have hord := hP.2 _ _ hz0 hval
    rw [← IsScalarTower.algebraMap_apply, phi_poly_eq, hπfw] at hord
    have hsep : ((tp πe.1).map τ).Separable := hπirr.separable.map
    have hsimple : (derivative ((tp πe.1).map τ)).eval α ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := α) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hπα)
      rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
    have hne : p.φ R.x - HahnSeries.C α ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hmpo; exact WithTop.top_ne_coe hmpo
    have hord2 := order_eval_simple (p.φ R.x) hx _ α rfl hπα hsimple hne
    rw [hord2] at hord
    have hmpk : (mp : ℤ) = k * (((supportP F S inp N).fins[i]).places[j]).e := by
      have := hmpo; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at this
      have h2 : (p.φ R.x - HahnSeries.C α).order = mp := by exact_mod_cast this
      rw [← h2, hord]
    -- the residue
    have hres' : p.res R.gVal = (mp : Ck) * aEvalP inp α β := by
      rw [hres, if_pos hVα, aEvalP_eq hC hd α β hVα]; ring
    obtain ⟨q0, hq0⟩ := hrat Ck L R p
    have hmp0 : (mp : Ck) ≠ 0 := by exact_mod_cast (show mp ≠ 0 by omega)
    have ha : aEvalP inp α β = τ (q0 / mp) := by
      rw [map_div₀, map_intCast, hq0, hres']; field_simp
    -- the reading
    obtain ⟨hμm, hμirr⟩ : (((supportP F S inp N).fins[i]).places[j]).μ.leadingCoeff = 1 ∧ Irreducible (tp (((supportP F S inp N).fins[i]).places[j]).μ) := ⟨pc.μlc, S.sound _ _ pc.μIrr⟩
    have hread := reading_eq (aListP inp) (((supportP F S inp N).fins[i]).places[j]) hμm hμirr θ hθ (q0 / mp) (by rw [eval_aList, ← hαθ, ← hβθ, ha])
    -- the multiplicity entry
    have hwd := Risch.GC.K.wdivFun_inl_of inp.C hsF hm i hi' j hj v hpl
    have hentry := resDivP_fin_entry F S inp N i hi' j hj
    rw [resDivP_s F S inp N, hwd]
    have hent : ((((resDivP F S inp N).2.2.fin.getD i []).getD j 0 : ℤ) : Ck) =
        τ (((((supportP F S inp N).fins[i]).places[j]).e : ℚ) * (q0 / mp) * (resDivP F S inp N).1) := by
      rw [← map_intCast τ, hentry]
      unfold resReadFinP at *
      rw [hread]
    rw [hent, hres', ha]
    have he0 : ((((supportP F S inp N).fins[i]).places[j]).e : Ck) ≠ 0 := by exact_mod_cast (show (((supportP F S inp N).fins[i]).places[j]).e ≠ 0 by have := pc.e_pos; omega)
    have hk0 : (k : Ck) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hP.1; omega)
    have hmpC : (mp : Ck) = (k : Ck) * ((((supportP F S inp N).fins[i]).places[j]).e : Ck) := by exact_mod_cast hmpk
    simp only [map_mul, map_div₀, map_natCast, map_intCast]
    rw [hmpC]
    field_simp
  · -- the place is not listed: residue and multiplicity are `0`
    rw [if_neg hVα] at hres
    rw [hres, mul_zero]
    have hz : Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 (.inl v) = 0 := by
      refine Risch.GC.K.wdivFun_inl_zero inp.C v fun fw hfw w hw hpl => hVα ?_
      obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 (show fw ∈ (supportP F S inp N).fins from hfw)
      have pc : Risch.GC.K.PlaceCheck S inp.C (powBK inp.C.n) (fibreP F S inp.C πe.1 N).π w :=
        Risch.GC.K.placeCheck_of (S := S) (C := inp.C) (B := powBK inp.C.n) (w := w)
          ((Risch.GC.K.checkFibre_spec (hsF.fibs _ hfw)).1 w hw)
      have hval := val_pi_pc inp.C (powBK inp.C.n) _ w pc v hpl
      rw [Risch.K0.Wrap.placeVal_eq] at hval
      have hlt := lt_of_eq_of_lt hval (show WithZero.exp (-(w.e : ℤ)) < 1 by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; have := pc.e_pos; omega)
      have hc := coeff0_of_val_lt R p hP _ hlt
      rw [← IsScalarTower.algebraMap_apply, fibreP_π] at hc
      rw [(phi_poly_x R p hx _).2] at hc
      obtain ⟨q, hq⟩ := dvd_of_mem_factorQ hV0 (List.mem_map.2 ⟨πe, hπe, rfl⟩)
      rw [hq, Polynomial.map_mul, eval_mul, eval_map, hc, zero_mul]
    rw [hz, Int.cast_zero, mul_zero]

end Main

end Risch.AlgC.M4.P7
