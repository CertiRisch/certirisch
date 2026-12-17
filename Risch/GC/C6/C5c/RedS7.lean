import Risch.GC.C5c.RedS7
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS6

/-!
# ADR 0065 C5c-3, S7: the squeeze `redDivK(div a) = div ā` (§19.24, review H-3)

For `a = Σ uⱼ·wⱼ` with `p`-integral coordinates and `ā ≠ 0`:
* `div ā ≤ redDivK(div a)` at finite places (`div_le_redDiv_aff hR`) and at places at infinity (`div_le_redDiv_inf hR`
  applied to `t^M·φ(a)`, with `redDivK(div(1/x)) = x̄_∞` there by S6);
* `deg redDivK(div a) ≤ 0`: `div a + M·x_∞ ≥ 0`, S5 and S6;
* `deg div ā = 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

lemma divOf_mul {a b : FF D} (ha : a ≠ 0) (hb : b ≠ 0) :
    divOf D (a * b) (mul_ne_zero ha hb) = divOf D a ha + divOf D b hb :=
  divOf_eq _ fun P => by
    rw [Risch.GC.K.Place.val_mul, val_divOf ha, val_divOf hb, ← WithZero.exp_add, Finsupp.add_apply, neg_add]

lemma divOf_pow {a : FF D} (ha : a ≠ 0) (k : ℕ) : divOf D (a ^ k) (pow_ne_zero k ha) = k • divOf D a ha :=
  divOf_eq _ fun P => by
    rw [val_pow, val_divOf ha, ← WithZero.exp_nsmul, Finsupp.smul_apply, smul_neg]

lemma phiInf_symm_xF : (Risch.GC.K.phiInf D).symm (xF D.atInf) = (xF D)⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv]

lemma divOf_invx_inr (w : Risch.GC.K.InfPlace D) :
    divOf D (xF D)⁻¹ (inv_ne_zero (Risch.GC.K.xF_ne_zero D)) (.inr w) = xInf D (.inr w) := by
  rw [xInf_inr, divOf_apply]
  change -WithZero.log (w.1.valuation (FF D.atInf) (Risch.GC.K.phiInf D (xF D)⁻¹)) = _
  rw [map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, val_xF_atInf, WithZero.log_exp, neg_neg]

lemma divOf_add_xInf_inr {a : FF D} (ha : a ≠ 0) {M : ℕ} {U : Risch.GC.K.OC D.atInf}
    (hUt : (U : FF D.atInf) = xF D.atInf ^ M * Risch.GC.K.phiInf D a) (w : Risch.GC.K.InfPlace D) :
    0 ≤ divOf D a ha (.inr w) + (M : ℤ) * xInf D (.inr w) := by
  have h1 : w.1.valuation (FF D.atInf) (U : FF D.atInf) ≤ 1 := w.1.valuation_le_one (K := FF D.atInf) U
  have hv : w.1.valuation (FF D.atInf) (Risch.GC.K.phiInf D a) = WithZero.exp (-(divOf D a ha (.inr w))) :=
    val_divOf ha (.inr w)
  rw [hUt, map_mul, map_pow, val_xF_atInf, hv, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_le_exp, nsmul_eq_mul] at h1
  rw [xInf_inr]
  linarith

lemma divOf_inl_nonneg_of_int {a : FF D} (ha : a ≠ 0) {A0 : Risch.GC.K.OC D} (hA0 : (A0 : FF D) = a)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) : 0 ≤ divOf D a ha (.inl v) := by
  have h1 : Risch.GC.K.Place.val D (.inl v) a ≤ 1 := by
    change v.valuation (FF D) a ≤ 1
    rw [← hA0]; exact v.valuation_le_one _
  rw [val_divOf ha, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

end Generic

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

include hR in
/-- `t̄^M·φ̄(LamK u) = LamK_∞(reflect)` for any `u` with `deg uⱼ + δⱼ ≤ M`. -/
lemma tpow_phi_LamK (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (M : ℕ) (u : Fin C.n → K[X]) (hdeg : ∀ j : Fin C.n, ((u j).natDegree : ℤ) + δ.getD j 0 ≤ M) :
    xF (Cb).atInf ^ M * Risch.GC.K.phiInf Cb (LamK C Cb (redBasisK R B) u) =
      LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => reflect (M - δ.getD j 0).toNat (u j)) := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set e' : Fin C.n ≃ Fin (Cb).n := finCongr hn.symm
  set u' : Fin (Cb).n → (Kbar R.p)[X] := fun j' => redK R (u (e'.symm j'))
  have hδ' : ∀ j' : Fin (Cb).n, δ.getD j' 0 = δ.getD (e'.symm j') 0 := fun j' => rfl
  have hdeg' : ∀ j' : Fin (Cb).n, ((u' j').natDegree : ℤ) + δ.getD j' 0 ≤ M := fun j' => by
    rw [hδ']
    have := natDegree_redK_le hR (u (e'.symm j')); have := hdeg (e'.symm j'); simp only [u']; omega
  have h1 := tpow_phi_sum hA' M u' hdeg' (delta_nonneg hA')
  rw [LamK_eq hn, LamK_eq hnI]
  have hre : (∑ i : Fin C.n, algebraMap (Kbar R.p)[X] (FF Cb) (redK R (u i)) *
      (redBasisK R B).elemR Cb (finCongr hn.symm i)) =
      ∑ j', algebraMap (Kbar R.p)[X] (FF Cb) (u' j') * (redBasisK R B).elemR Cb j' := by
    rw [← e'.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', Equiv.symm_apply_apply]
    rfl
  rw [hre, h1, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u', Equiv.symm_apply_apply, redK_reflect hR]
  rfl

lemma exists_deg_bound (δ : List ℤ) {n : ℕ} (u : Fin n → K[X]) :
    ∃ M : ℕ, ∀ j : Fin n, ((u j).natDegree : ℤ) + δ.getD j 0 ≤ M := by
  obtain ⟨N, hN⟩ := exists_delta_bound δ n
  refine ⟨N + ∑ j, (u j).natDegree, fun j => ?_⟩
  have := Finset.single_le_sum (f := fun j => (u j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have := hN j
  push_cast
  have : ((u j).natDegree : ℤ) ≤ ∑ j, ((u j).natDegree : ℤ) := by exact_mod_cast ‹(u j).natDegree ≤ _›
  omega

lemma LamF_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (u : Fin C.n → K[X]) :
    IsIntegral K[X] (LamF C B u) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt hmax.1.1 i)

lemma LamFi_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (v : Fin C.atInf.n → K[X]) :
    IsIntegral K[X] (LamF C.atInf Bi v) :=
  IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) i)

/-- **S7, the squeeze.** For `a = Σ uⱼ·wⱼ` with `p`-integral coordinates and nonzero reduction,
`redDivK(div a) = div ā`. -/
theorem redDiv_divOf_LamF (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i)) (ha0 : LamF C B u ≠ 0)
    (ha'0 : LamK C Cb (redBasisK R B) u ≠ 0) :
    redDivK R C B Bi (divOf C (LamF C B u) ha0) = divOf Cb (LamK C Cb (redBasisK R B) u) ha'0 := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  set a := LamF C B u
  set a' := LamK C Cb (redBasisK R B) u
  -- the affine inequality
  have haff : ∀ w, divOf Cb a' ha'0 (.inl w) ≤ redDivK R C B Bi (divOf C a ha0) (.inl w) := fun w =>
    div_le_redDiv_aff (a := ⟨a, LamF_isIntegral hA u⟩) (a' := ⟨a', LamK_isIntegral hfI hn u⟩) hR hA hg ha0 hu rfl rfl
      ha'0 w
  -- the chart at infinity
  obtain ⟨M, hM⟩ := exists_deg_bound δ u
  set vI : Fin C.atInf.n → K[X] := fun j => reflect (M - δ.getD j 0).toNat (u j)
  have hvI : ∀ j, IntP hR (vI j) := fun j => IntP_reflect (hu j) _
  have hU : xF C.atInf ^ M * Risch.GC.K.phiInf C a = LamF C.atInf Bi vI :=
    tpow_phi_sum hA M u hM (delta_nonneg hA)
  have hU' : xF (Cb).atInf ^ M * Risch.GC.K.phiInf Cb a' = LamK C.atInf (Cb).atInf (redBasisK R Bi) vI :=
    tpow_phi_LamK hR hA hg M u hM
  have hxI : xF C.atInf ≠ 0 := xF_atInf_ne_zero C
  have hxI' : xF (Cb).atInf ≠ 0 := xF_atInf_ne_zero Cb
  obtain ⟨U, hUc⟩ : ∃ U : Risch.GC.K.OC C.atInf, (U : FF C.atInf) = LamF C.atInf Bi vI :=
    ⟨⟨_, LamFi_isIntegral hA vI⟩, rfl⟩
  obtain ⟨U', hUc'⟩ : ∃ U' : Risch.GC.K.OC (Cb).atInf, (U' : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasisK R Bi) vI :=
    ⟨⟨_, LamK_isIntegral hf' hnI vI⟩, rfl⟩
  have hUt : (U : FF C.atInf) = xF C.atInf ^ M * Risch.GC.K.phiInf C a := by rw [hUc, hU]
  have hUt' : (U' : FF (Cb).atInf) = xF (Cb).atInf ^ M * Risch.GC.K.phiInf Cb a' := by rw [hUc', hU']
  have hU0 : (U : FF C.atInf) ≠ 0 := by
    rw [hUt]; exact mul_ne_zero (pow_ne_zero _ hxI) ((_root_.map_ne_zero _).2 ha0)
  have hU'0 : (U' : FF (Cb).atInf) ≠ 0 := by
    rw [hUt']; exact mul_ne_zero (pow_ne_zero _ hxI') ((_root_.map_ne_zero _).2 ha'0)
  have hsym : (Risch.GC.K.phiInf C).symm (U : FF C.atInf) = (xF C)⁻¹ ^ M * a := by
    rw [hUt, map_mul, map_pow, phiInf_symm_xF, RingEquiv.symm_apply_apply]
  have hsym' : (Risch.GC.K.phiInf Cb).symm (U' : FF (Cb).atInf) = (xF Cb)⁻¹ ^ M * a' := by
    rw [hUt', map_mul, map_pow, phiInf_symm_xF, RingEquiv.symm_apply_apply]
  have hxinv : (xF C)⁻¹ ≠ 0 := inv_ne_zero (Risch.GC.K.xF_ne_zero C)
  have hxinv' : (xF Cb)⁻¹ ≠ 0 := inv_ne_zero (Risch.GC.K.xF_ne_zero Cb)
  have hφ0 : (Risch.GC.K.phiInf C).symm (U : FF C.atInf) ≠ 0 := by
    rw [hsym]; exact mul_ne_zero (pow_ne_zero _ hxinv) ha0
  have hφ'0 : (Risch.GC.K.phiInf Cb).symm (U' : FF (Cb).atInf) ≠ 0 := by
    rw [hsym']; exact mul_ne_zero (pow_ne_zero _ hxinv') ha'0
  have hD : divOf C ((Risch.GC.K.phiInf C).symm (U : FF C.atInf)) hφ0 = M • divOf C (xF C)⁻¹ hxinv + divOf C a ha0 := by
    rw [← divOf_pow hxinv M, ← divOf_mul (pow_ne_zero M hxinv) ha0]
    exact divOf_eq _ fun P => by rw [hsym, val_divOf]
  have hD' : divOf Cb ((Risch.GC.K.phiInf Cb).symm (U' : FF (Cb).atInf)) hφ'0 =
      M • divOf Cb (xF Cb)⁻¹ hxinv' + divOf Cb a' ha'0 := by
    rw [← divOf_pow hxinv' M, ← divOf_mul (pow_ne_zero M hxinv') ha'0]
    exact divOf_eq _ fun P => by rw [hsym', val_divOf]
  have hinf : ∀ w, divOf Cb a' ha'0 (.inr w) ≤ redDivK R C B Bi (divOf C a ha0) (.inr w) := fun w => by
    have key := div_le_redDiv_inf hR hA hg hU0 hvI hUc hUc' hU'0 hφ0 hφ'0 w
    have h1 : divOf Cb ((Risch.GC.K.phiInf Cb).symm (U' : FF (Cb).atInf)) hφ'0 (.inr w) =
        (M : ℤ) * xInf Cb (.inr w) + divOf Cb a' ha'0 (.inr w) := by
      rw [hD', Finsupp.add_apply, Finsupp.smul_apply, divOf_invx_inr, nsmul_eq_mul]
    have h2 : redDivK R C B Bi (divOf C ((Risch.GC.K.phiInf C).symm (U : FF C.atInf)) hφ0) (.inr w) =
        (M : ℤ) * xInf Cb (.inr w) + redDivK R C B Bi (divOf C a ha0) (.inr w) := by
      rw [hD, redDiv_add, redDiv_nsmul, Finsupp.add_apply, Finsupp.smul_apply, redDiv_inv_x hR,
        redDiv_xInf hR hA hg, nsmul_eq_mul]
    rw [h1, h2] at key
    exact le_of_add_le_add_left key
  have hle : divOf Cb a' ha'0 ≤ redDivK R C B Bi (divOf C a ha0) := by
    rintro (w | w)
    · exact haff w
    · exact hinf w
  -- degrees
  have hE : 0 ≤ divOf C a ha0 + M • xInf C := by
    obtain ⟨A0, hA0⟩ : ∃ A0 : Risch.GC.K.OC C, (A0 : FF C) = a := ⟨⟨a, LamF_isIntegral hA u⟩, rfl⟩
    rintro (v | w)
    · rw [Finsupp.add_apply, Finsupp.smul_apply, xInf_inl, smul_zero, add_zero]
      exact divOf_inl_nonneg_of_int ha0 hA0 v
    · rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      exact divOf_add_xInf_inr ha0 hUt w
  have hdeg : Divisor.deg Cb (redDivK R C B Bi (divOf C a ha0)) ≤ Divisor.deg Cb (divOf Cb a' ha'0) := by
    have h1 := deg_redDiv_le hR hA hg hE
    rw [redDiv_add, redDiv_nsmul, redDiv_xInf hR hA hg, deg_add, deg_nsmul, deg_add, deg_nsmul, deg_divOf hA,
      deg_xInf, deg_xInf, hn, zero_add] at h1
    rw [deg_divOf hA']
    exact add_le_iff_nonpos_left.1 h1
  exact (eq_of_le_of_deg_le hle hdeg).symm

end Risch.GC.C5c.OverK
