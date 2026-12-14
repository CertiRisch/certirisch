import Risch.GC.C4b.InfBound
import Risch.GC.C4.ResDiv

/-!
# ADR 0065 C4b-S2 at infinity: the valuations through expansions

* `inf_place_series`: at every infinite place `p` there is `ψ = ε ∘ φ : FF C → L((s))` (C2's witness on `C.atInf`)
  with `v_p(z) = exp(−ord ψ(z))` for `z ≠ 0`, and `ord ψ(x) = −e` (`e ≥ 1`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GC.C2 Risch.GC.C4 IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **The places at infinity as Laurent maps.** -/
theorem inf_place_series (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (p : Risch.GC.K.InfPlace C) :
    ∃ (μ : PQ) (_ : Fact (Irreducible (tp μ))) (e : ℕ) (ψ : FF C →+* LaurentSeries (AdjoinRoot (tp μ))),
      1 ≤ e ∧ (ψ (xF C)).order = -(e : ℤ) ∧
      ∀ z : FF C, z ≠ 0 → Risch.GC.K.Place.val C (.inr p) z = WithZero.exp (-(ψ z).order) := by
  classical
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf C hl (Fact.out)⟩
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C (Fact.out) hn hl)
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf (Fact.out) hn (Risch.GC.R2.atInf_low_length C))
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  set fw := fibreC2 F S C.atInf Bi mci pX
  have hfw : Risch.GC.K.checkFibreK S C.atInf Bi fw = true := checkFibre_fibreC2 F S hBi hmaxI hspanI pX
    (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have hπ : fw.π = Risch.GC.pXK := fibreC2_π F S C.atInf Bi mci pX
  have hs : Risch.GC.K.SuppFacts S C B mc Bi mci ⟨[], fw⟩ :=
    ⟨hmax, Risch.GC.K.span_eq_integralClosure C B mc hB, hmaxI, fun _ h => absurd h (List.not_mem_nil),
      hfw, hπ, fun i j hi => absurd hi (by simp)⟩
  obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hs p
  set wi := fw.places.get ⟨i, hi⟩ with hwi
  obtain ⟨w, ε, hε, hv, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hmaxI fw hπ hfw ⟨i, hi⟩
  have hpw : p = w := (huniq p).1 hPl
  subst hpw
  have pc : Risch.GC.K.PlaceCheck S C.atInf Bi fw.π wi :=
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have hirr : Irreducible (tp wi.μ) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  haveI : Fact (Irreducible (tp wi.μ)) := ⟨hirr⟩
  rw [hπ] at pc
  set ψ : FF C →+* LaurentSeries (AdjoinRoot (tp wi.μ)) := ε.comp (Risch.GC.K.phiInf C : FF C →+* FF C.atInf)
  have ht := Risch.GC.K.orderTop_t hε pc
  have hεt : ε (xF C.atInf) ≠ 0 := (map_ne_zero ε).2 (Risch.GC.K.xF_ne_zero C.atInf)
  have hord_t : (ε (xF C.atInf)).order = wi.e := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hεt
    rw [ht] at this; exact_mod_cast this
  refine ⟨wi.μ, ⟨hirr⟩, wi.e, ψ, pc.e_pos, ?_, fun z hz => ?_⟩
  · have hψx : ψ (xF C) = (ε (xF C.atInf))⁻¹ := by
      simp only [ψ, RingHom.comp_apply, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF, map_inv₀]
    have hinv : (ε (xF C.atInf))⁻¹ ≠ 0 := inv_ne_zero hεt
    have hmul := HahnSeries.order_mul hεt hinv
    rw [mul_inv_cancel₀ hεt, HahnSeries.order_one, hord_t] at hmul
    rw [hψx]; omega
  · have hψz : ψ z ≠ 0 := (map_ne_zero ψ).2 hz
    refine Risch.GC.K.val_eq_of_bridge fun k => ?_
    rw [hbr z k]
    have h1 : (ε (Risch.GC.K.phiInf C z)).orderTop = ((ψ z).order : WithTop ℤ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hψz).symm
    rw [h1]

section ValR

variable [Fact (Irreducible C.atInf.toPolyK)]

local notation "tI" => algebraMap (RatFunc ℚ) (FF C.atInf) (RatFunc.X : RatFunc ℚ)

/-- At a prime of `O_∞` containing `t`, a polynomial in `t` with nonzero constant term is a unit. -/
lemma val_poly_unit (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal) {q : Polynomial ℚ}
    (hq : q.coeff 0 ≠ 0) : Q.valuation (FF C.atInf) (algebraMap (Polynomial ℚ) (FF C.atInf) q) = 1 := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (Risch.GC.K.OC C.atInf) (FF C.atInf),
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  obtain ⟨q', hq'⟩ : Polynomial.X ∣ q - Polynomial.C (q.coeff 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  have h0 : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) (Polynomial.C (q.coeff 0)) ∈ Q.asIdeal := by
    have : Polynomial.C (q.coeff 0) = q - Polynomial.X * q' := by rw [← hq']; ring
    rw [this, map_sub, map_mul]
    exact Q.asIdeal.sub_mem hmem (Q.asIdeal.mul_mem_right _ hQ)
  have hu : IsUnit (algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) (Polynomial.C (q.coeff 0))) :=
    (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hq)).map _
  exact Q.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ h0 hu))

/-- `v(σ(a)) = v(t)^{−deg a}` at a prime containing `t` (`a ≠ 0`), and `≤` that always. -/
lemma val_sig_eq (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal) {a : Polynomial ℚ}
    (ha : a ≠ 0) :
    Q.valuation (FF C.atInf) (algebraMap (RatFunc ℚ) (FF C.atInf)
      (Risch.GC.K.sigK (algebraMap (Polynomial ℚ) (RatFunc ℚ) a))) =
      (Q.valuation (FF C.atInf) tI ^ a.natDegree)⁻¹ := by
  have h := congrArg (algebraMap (RatFunc ℚ) (FF C.atInf)) (Risch.GC.K.sigG_rev a a.natDegree le_rfl)
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  have hc : (∑ j ∈ Finset.range (a.natDegree + 1), Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j).coeff 0 ≠ 0 := by
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hb),
      mul_zero]) (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
    rw [Polynomial.coeff_C_mul, pow_zero, Polynomial.coeff_one_zero, mul_one, Nat.sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 ha
  have hv := congrArg (Q.valuation (FF C.atInf)) h
  rw [val_poly_unit Q hQ hc, map_mul, map_pow] at hv
  exact eq_inv_of_mul_eq_one_right hv.symm


/-- **`r`'s valuation at an infinite place:** for `r = (Σ A_j B_j)/V` on C1's acceptance basis,
`v_p(φ r) ≤ v_p(t)^{−K_r}` whenever `deg A_j + δ_j − deg V ≤ K_r` for every `A_j ≠ 0`. -/
lemma val_r_le {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal)
    (A : Fin C.n → Polynomial ℚ) {V : Polynomial ℚ} (hV : V ≠ 0) (Kr : ℤ)
    (hK : ∀ j : Fin C.n, A j ≠ 0 → ((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree ≤ Kr) :
    Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C ((∑ j : Fin C.n, A j • B.elemR C j) *
      (algebraMap (Polynomial ℚ) (FF C) V)⁻¹)) ≤ Q.valuation (FF C.atInf) tI ^ (-Kr) := by
  classical
  obtain ⟨-, -, hφB, hBint⟩ := accept_facts hA
  set vt := Q.valuation (FF C.atInf) tI
  have hvt0 : 0 < vt := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 RatFunc.X_ne_zero)
  have hvt1 : vt ≤ 1 := by
    have : tI = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
        (algebraMap (Polynomial ℚ) (Risch.GC.K.OC C.atInf) Polynomial.X) := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf),
        RatFunc.algebraMap_X]
    rw [show vt = Q.valuation (FF C.atInf) tI from rfl, this]
    exact HeightOneSpectrum.valuation_le_one _ _
  have hφ : ∀ q : Polynomial ℚ, Risch.GC.K.phiInf C (algebraMap (Polynomial ℚ) (FF C) q) =
      algebraMap (RatFunc ℚ) (FF C.atInf) (Risch.GC.K.sigK (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) := fun q => by
    rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C), Risch.GC.K.phiInf_algebraMap]
  have hVv : Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C (algebraMap (Polynomial ℚ) (FF C) V)) =
      (vt ^ V.natDegree)⁻¹ := by rw [hφ]; exact val_sig_eq Q hQ hV
  rw [map_mul, map_inv₀, map_mul, map_inv₀, hVv, inv_inv, map_sum]
  rw [show Q.valuation (FF C.atInf) (∑ j : Fin C.n, Risch.GC.K.phiInf C (A j • B.elemR C j)) * vt ^ V.natDegree =
    Q.valuation (FF C.atInf) ((∑ j : Fin C.n, Risch.GC.K.phiInf C (A j • B.elemR C j)) * tI ^ V.natDegree) by
      rw [map_mul, map_pow]]
  rw [Finset.sum_mul]
  refine Valuation.map_sum_le _ fun j _ => ?_
  by_cases hj : A j = 0
  · rw [hj, zero_smul, map_zero, zero_mul, map_zero]; exact zero_le'
  have hφB' : Risch.GC.K.phiInf C (B.elemR C j) = algebraMap (RatFunc ℚ) (FF C.atInf)
      ((RatFunc.X : RatFunc ℚ) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    rw [← hφB j, phiInf_eq]; rfl
  rw [Algebra.smul_def, (Risch.GC.K.phiInf C).map_mul, hφ, hφB']
  rw [map_mul, map_mul, map_mul, map_pow, val_sig_eq Q hQ hj, map_zpow₀, map_zpow₀]
  have hBv := HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q (⟨_, hBint j⟩ : Risch.GC.K.OC C.atInf)
  change Q.valuation (FF C.atInf) (Bi.elemR C.atInf j) ≤ 1 at hBv
  calc (vt ^ (A j).natDegree)⁻¹ * (vt ^ (-(δ.getD j 0)) * Q.valuation (FF C.atInf) (Bi.elemR C.atInf j)) *
        vt ^ V.natDegree
      ≤ (vt ^ (A j).natDegree)⁻¹ * (vt ^ (-(δ.getD j 0)) * 1) * vt ^ V.natDegree := by gcongr
    _ = vt ^ (-(((A j).natDegree : ℤ) + δ.getD j 0 - V.natDegree)) := by
      rw [mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hvt0.ne', ← zpow_add₀ hvt0.ne']
      ring_nf
    _ ≤ vt ^ (-Kr) := zpow_le_zpow_right_of_le_one₀ hvt0 hvt1 (by linarith [hK j hj])

end ValR

section Deriv

open scoped Differential Risch

local instance instFactMonicC4bv (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- **Trager's Lemma [3] in valuation form, applied:** if `w′ = r` and `v_p(r) ≤ v_p(x)^{K_r}`, then
`v_p(w) ≤ v_p(x)^K` for `K ≥ K_r + 1` (`K ≥ 0`). -/
theorem val_w_le (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (p : Risch.GC.K.InfPlace C) {w r : FF C} (hw : w′ = r)
    (Kr : ℤ) (hr : Risch.GC.K.Place.val C (.inr p) r ≤ Risch.GC.K.Place.val C (.inr p) (xF C) ^ Kr) (K : ℕ)
    (hK : Kr + 1 ≤ K) :
    Risch.GC.K.Place.val C (.inr p) w ≤ Risch.GC.K.Place.val C (.inr p) (xF C) ^ K := by
  obtain ⟨μ, hμ, e, ψ, he, hx, hval⟩ := inf_place_series hn hl p
  have hvx : Risch.GC.K.Place.val C (.inr p) (xF C) = WithZero.exp (e : ℤ) := by
    rw [hval _ (Risch.GC.K.xF_ne_zero C), hx, neg_neg]
  by_cases hw0 : w = 0
  · rw [hw0, show Risch.GC.K.Place.val C (.inr p) 0 = 0 from map_zero (p.1.valuation (FF C.atInf)) ▸ by
      simp [Risch.GC.K.Place.val]]
    exact zero_le'
  have hKe : Risch.GC.K.Place.val C (.inr p) (xF C) ^ K = WithZero.exp ((e : ℤ) * K) := by
    rw [hvx, ← WithZero.exp_nsmul]; congr 1; simp [mul_comm]
  rw [hKe, hval w hw0, WithZero.exp_le_exp]
  by_cases hk : (ψ w).order = 0
  · rw [hk]; positivity
  have hd := order_deriv_inf ψ he hx hw0 hk
  have hr0 : r ≠ 0 := by
    intro h0
    have hm := ld_map ψ w
    rw [hw, h0, map_zero, zero_mul] at hm
    exact ld_ne_zero ((map_ne_zero ψ).2 hw0) hk hm
  rw [hvx, hval r hr0, ← WithZero.exp_zsmul, WithZero.exp_le_exp, ← hw, hd] at hr
  simp only [smul_eq_mul] at hr
  nlinarith

end Deriv

end Risch.GC.C4b
