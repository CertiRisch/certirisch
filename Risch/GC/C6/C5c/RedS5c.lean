import Risch.GC.C5c.RedS5c
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS5

/-!
# ADR 0065 C5c-3, S5 part (c): reductions of `L(m·x_∞ − P)` lie in `L_{C̄}(m·x̄_∞ − redPlaceK P)`

For `f = LamF (uOf e) ∈ L(m·x_∞ − P)` with `e` `p`-integral:
* at a finite place `w̄`: `f` vanishes at `P`, so (after an integer scale prime to `p`) `f̄ ∈ redIdealK P`;
* at a place `w̄` at infinity: `t^m·φ(f)` lies in the lattice at infinity (`tpow_phi_sum`) and vanishes at `P` when `P`
  is in that chart, so its reduction `t̄^m·φ̄(f̄)` lies in `redIdealInfK P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

lemma delta_nonneg {F : Type} [Field F] [DecidableEq F] {D : Curve F} {B Bi : OrderBasis F} {mc mci : MaxCert F}
    (hA : AC.checkAccept D B mc Bi mci δ = true) (j : Fin D.n) : 0 ≤ δ.getD j 0 := by
  have h := hA
  unfold AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have hlen : δ.length = D.n := h.1.1.1.1.1.2
  have h0 : δ.getD 0 1 = 0 := h.1.1.1.1.2
  rcases h.1.1.1.2 j j.2 with hj | hj
  · rw [hj]
    rcases δ with _ | ⟨a, L⟩
    · simp at h0
    · simp only [List.getD_cons_zero] at h0 ⊢; omega
  · omega

lemma natDegree_uOf_le (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → K) (j : Fin C.n) :
    ((uOf C δ m e j).natDegree : ℤ) + δ.getD j 0 ≤ m ∨ uOf C δ m e j = 0 := by
  by_cases h : lenN C δ m j = 0
  · right; simp only [uOf]; rw [Finset.sum_eq_zero]; intro a _; exact absurd a.2 (by omega)
  · left
    have hle : (uOf C δ m e j).natDegree ≤ lenN C δ m j - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hpos : 0 < (m : ℤ) - δ.getD j 0 + 1 := by
      by_contra hc; push Not at hc; exact h (by simp only [lenN]; exact Int.toNat_eq_zero.2 hc)
    have hl : (lenN C δ m j : ℤ) = m - δ.getD j 0 + 1 := by simp only [lenN]; exact Int.toNat_of_nonneg hpos.le
    omega

/-- `t^m·φ(f) = LamF_∞(reflect)` for `f = LamF (uOf e)`. -/
lemma tpow_phi_uOf (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m)
    (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → K) :
    xF C.atInf ^ m * Risch.GC.K.phiInf C (LamF C B (uOf C δ m e)) =
      LamF C.atInf Bi (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  rw [LamF, tpow_phi_sum hA m _ (fun j => ?_) (delta_nonneg hA)]
  · rfl
  · rcases natDegree_uOf_le m e j with h | h
    · exact h
    · rw [h, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm j

include hR in
/-- The same on `C̄`, for the reductions. -/
lemma tpow_phi_uOf_red (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → K) :
    xF (Cb).atInf ^ m * Risch.GC.K.phiInf Cb (LamK C Cb (redBasisK R B) (uOf C δ m e)) =
      LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set e' : Fin C.n ≃ Fin (Cb).n := finCongr hn.symm
  set u' : Fin (Cb).n → (Kbar R.p)[X] := fun j' => redK R (uOf C δ m e (e'.symm j'))
  have hδ' : ∀ j' : Fin (Cb).n, δ.getD j' 0 = δ.getD (e'.symm j') 0 := fun j' => rfl
  have hdeg : ∀ j' : Fin (Cb).n, ((u' j').natDegree : ℤ) + δ.getD j' 0 ≤ m := fun j' => by
    rw [hδ']
    rcases natDegree_uOf_le m e (e'.symm j') with h | h
    · have := natDegree_redK_le hR (uOf C δ m e (e'.symm j')); simp only [u']; omega
    · simp only [u', h, redK_zero hR, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm _
  have h1 := tpow_phi_sum hA' m u' hdeg (delta_nonneg hA')
  rw [LamK_eq hn, LamK_eq hnI]
  have hre : (∑ i : Fin C.n, algebraMap (Kbar R.p)[X] (FF Cb) (redK R (uOf C δ m e i)) *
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

lemma place_val_natCast {M : ℕ} (hM : M ≠ 0) (P : Risch.GC.K.Place C) : Risch.GC.K.Place.val C P (M : FF C) = 1 := by
  have hMq : (M : K) ≠ 0 := by exact_mod_cast hM
  rcases P with v | w
  · change v.valuation (FF C) (M : FF C) = 1
    rw [← map_natCast (algebraMap K (FF C)) M]; exact val_const_eq_one v hMq
  · change w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (M : FF C)) = 1
    rw [map_natCast, ← map_natCast (algebraMap K (FF C.atInf)) M]; exact val_const_eq_one w.1 hMq

lemma val_C_red {D : Curve (Kbar R.p)} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF D)]
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) {c : Kbar R.p} (hc : c ≠ 0) :
    v.valuation (FF D) (algebraMap (Kbar R.p)[X] (FF D) (Polynomial.C c)) = 1 := by
  rw [show Polynomial.C c = algebraMap (Kbar R.p) (Kbar R.p)[X] c from rfl, ← IsScalarTower.algebraMap_apply]
  exact val_const_eq_one v hc

include hR in
lemma redK_C_natCast (M : ℕ) : redK R (Polynomial.C (M : K)) = Polynomial.C (M : Kbar R.p) := by
  ext k
  rw [coeff_redK hR, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rw [res_eq_σS hR ⟨_, natCast_mem _ M⟩, show (⟨(M : K), natCast_mem _ M⟩ : ZS hR) = (M : ZS hR) from
      Subtype.ext (by simp), map_natCast, map_natCast]
  · rw [res_zero hR, map_zero]

lemma IntP_C_natCast (M : ℕ) : IntP hR (Polynomial.C (M : K)) := fun k => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact natCast_mem (ZS hR) M
  · exact (ZS hR).zero_mem

lemma natCast_Kbar_ne {M : ℕ} (hM : (M : ZMod R.p) ≠ 0) : (M : Kbar R.p) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod R.p) (Kbar R.p))]; exact (map_ne_zero_iff _ (algebraMap (ZMod R.p) (Kbar R.p)).injective).2 hM

lemma valQ_t (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) :
    Q.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-(xInf C (placeOf C Q))) := by
  unfold placeOf
  split_ifs with ht
  · exact val_xF_atInf C ⟨Q, ht⟩
  · rw [xInf_inl, neg_zero, WithZero.exp_zero]; exact val_xF_atInf_of_not_mem Q ht

/-- **S5 part (c).** The reduction of a `p`-integral `f ∈ L(m·x_∞ − P)` lies in `L_{C̄}(m·x̄_∞ − redPlaceK P)`. -/
theorem red_mem_LSpace (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m) (P : Risch.GC.K.Place C)
    {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → K} (he : ∀ k, e k ∈ ZS hR)
    (hf : LamF C B (uOf C δ m e) ∈ Risch.GC.K.LSpace C (m • xInf C - Finsupp.single P 1)) :
    LamK C Cb (redBasisK R B) (uOf C δ m e) ∈ Risch.GC.K.LSpace Cb (m • xInf Cb - redPlaceK R C B Bi P) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set u := uOf C δ m e
  have hu : ∀ j, IntP hR (u j) := IntP_uOf hR m he
  set f := LamF C B u
  set fb := LamK C Cb (redBasisK R B) u
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  -- the value of `f` at `P`
  have hfP := hf P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hfP
  rintro (w | w)
  · -- a finite place of `C̄`
    rw [Finsupp.sub_apply, Finsupp.smul_apply, xInf_inl, smul_zero, zero_sub]
    change w.valuation (FF Cb) fb ≤ _
    rcases P with v | w'
    · -- `P` finite: `f̄ ∈ redIdealK P`
      have hfv : Risch.GC.K.Place.val C (.inl v) f < 1 := by
        refine lt_of_le_of_lt hfP ?_
        rw [Finsupp.smul_apply, xInf_inl, smul_zero, zero_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      obtain ⟨y, hy⟩ : ∃ y : Risch.GC.K.OC Cb, (y : FF Cb) = latKK R C B u :=
        ⟨⟨latKK R C B u, LamK_isIntegral hfI hn u⟩, rfl⟩
      have hmem : y ∈ redIdealK R C B (.inl v) :=
        Submodule.subset_span ⟨u, fun i k => (isInt_iff_ZS hR _).2 (hu i k), hfv, hy⟩
      have hle := intValuation_le_of_mem w (redIdeal_ne_bot hR hA hg v) hmem
      have hv : w.valuation (FF Cb) (y : FF Cb) ≤ _ :=
        (HeightOneSpectrum.valuation_of_algebraMap (K := FF Cb) w y).trans_le hle
      have hval : w.valuation (FF Cb) (latKK R C B u) = w.valuation (FF Cb) fb := rfl
      have hred : redPlaceK R C B Bi (.inl v) (.inl w) =
          (Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealK R C B (.inl v))) : ℤ) := by
        simp only [redPlaceK, Finsupp.add_apply, factorsFin_inl_apply]
        split_ifs
        · rw [Finsupp.coe_zero, Pi.zero_apply, add_zero]
        · rw [factorsInf_inl, add_zero]
      rw [hred, ← hval, ← hy]
      exact hv
    · -- `P` at infinity: no affine part
      rw [redPlace_inr_inl, neg_zero, WithZero.exp_zero]
      exact val_le_one_of_isIntegral w (LamK_isIntegral hfI hn u)
  · -- a place of `C̄` at infinity
    rw [Finsupp.sub_apply, Finsupp.smul_apply, xInf_inr, nsmul_eq_mul]
    change w.1.valuation (FF (Cb).atInf) (Risch.GC.K.phiInf Cb fb) ≤ _
    set vI : Fin C.atInf.n → K[X] := fun j => reflect (m - δ.getD j 0).toNat (u j)
    have hvI : ∀ j, IntP hR (vI j) := fun j => IntP_reflect (hu j) _
    have hB := tpow_phi_uOf_red hR hA hg m hm e
    have hfI' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
    set L := LamK C.atInf (Cb).atInf (redBasisK R Bi) vI
    -- `v(φ̄ f̄) = v(L)·exp(m·e)`
    have hsplit : w.1.valuation (FF (Cb).atInf) (Risch.GC.K.phiInf Cb fb) =
        w.1.valuation (FF (Cb).atInf) L * WithZero.exp ((m : ℤ) * eInf Cb w) := by
      have := congrArg (w.1.valuation (FF (Cb).atInf)) hB
      rw [map_mul, map_pow, val_xF_atInf Cb w] at this
      have h1 : WithZero.exp (-(eInf Cb w : ℤ)) ^ m * WithZero.exp ((m : ℤ) * eInf Cb w) = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
        congr 1; simp only [nsmul_eq_mul]; ring
      rw [← this, mul_right_comm, h1, one_mul]
    have hLbound : w.1.valuation (FF (Cb).atInf) L ≤ WithZero.exp (-(redPlaceK R C B Bi P (.inr w))) := by
      by_cases hP : ∃ Q, placeOf C Q = P
      · obtain ⟨Q, rfl⟩ := hP
        rw [redPlace_placeOf_inr]
        have hAI := tpow_phi_uOf (Bi := Bi) hA m hm e
        have hQ : latQKi C Bi vI = xF C.atInf ^ m * Risch.GC.K.phiInf C f := hAI.symm
        -- the lattice element vanishes at `P`
        have hval : Risch.GC.K.Place.val C (placeOf C Q) ((Risch.GC.K.phiInf C).symm (latQKi C Bi vI)) < 1 := by
          rw [val_placeOf, RingEquiv.apply_symm_apply, hQ, map_mul, map_pow, valQ_t, ← val_placeOf]
          have hfP' := hfP
          rw [Finsupp.smul_apply, nsmul_eq_mul] at hfP'
          calc WithZero.exp (-(xInf C (placeOf C Q))) ^ m * Risch.GC.K.Place.val C (placeOf C Q) f
              ≤ WithZero.exp (-(xInf C (placeOf C Q))) ^ m * WithZero.exp ((m : ℤ) * xInf C (placeOf C Q) - 1) := by
                gcongr
            _ = WithZero.exp (-1) := by
                rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp only [nsmul_eq_mul]; ring
            _ < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
        obtain ⟨y, hy⟩ : ∃ y : Risch.GC.K.OC (Cb).atInf, (y : FF (Cb).atInf) = latKKi R C Bi vI :=
          ⟨⟨latKKi R C Bi vI, LamK_isIntegral hfI' hnI vI⟩, rfl⟩
        have hmem : y ∈ redIdealInfK R C Bi (placeOf C Q) :=
          Submodule.subset_span ⟨vI, fun i k => (isInt_iff_ZS hR _).2 (hvI i k), hval, hy⟩
        have hle := intValuation_le_of_mem w.1 (redIdealInf_ne_bot hR hA hg Q) hmem
        have hv : w.1.valuation (FF (Cb).atInf) (y : FF (Cb).atInf) ≤ _ :=
          (HeightOneSpectrum.valuation_of_algebraMap (K := FF (Cb).atInf) w.1 y).trans_le hle
        rw [hy] at hv
        exact hv
      · -- `P` has `x = 0`: only integrality is needed
        rcases P with v | w'
        · have hx : algebraMap K[X] (Risch.GC.K.OC C) X ∈ v.asIdeal := by
            by_contra hx
            exact hP (exists_placeOf (.inl v) fun v' h => by cases h; exact hx)
          rw [redPlace_inr_of_mem B v hx, neg_zero, WithZero.exp_zero]
          exact val_le_one_of_isIntegral w.1 (LamK_isIntegral hfI' hnI vI)
        · exact absurd (exists_placeOf (.inr w') fun v' h => by cases h) hP
    rw [hsplit]
    calc w.1.valuation (FF (Cb).atInf) L * WithZero.exp ((m : ℤ) * eInf Cb w)
        ≤ WithZero.exp (-(redPlaceK R C B Bi P (.inr w))) * WithZero.exp ((m : ℤ) * eInf Cb w) := by gcongr
      _ = _ := by rw [← WithZero.exp_add]; congr 1; ring

end Risch.GC.C5c.OverK
