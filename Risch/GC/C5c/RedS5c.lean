import Risch.GC.C5c.RedS5

/-!
# ADR 0065 C5c-3, S5 part (c): reductions of `L(m·x_∞ − P)` lie in `L_{C̄}(m·x̄_∞ − redPlace P)`

For `f = LamF (uOf e) ∈ L(m·x_∞ − P)` with `e` `p`-integral:
* at a finite place `w̄`: `f` vanishes at `P`, so (after an integer scale prime to `p`) `f̄ ∈ redIdeal P`;
* at a place `w̄` at infinity: `t^m·φ(f)` lies in the lattice at infinity (`tpow_phi_sum`) and vanishes at `P` when `P`
  is in that chart, so its reduction `t̄^m·φ̄(f̄)` lies in `redIdealInf P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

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

lemma natDegree_uOf_le (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) (j : Fin C.n) :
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
    (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    xF C.atInf ^ m * K.phiInf C (LamF C B (uOf C δ m e)) =
      LamF C.atInf Bi (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  rw [LamF, tpow_phi_sum hA m _ (fun j => ?_) (delta_nonneg hA)]
  · rfl
  · rcases natDegree_uOf_le m e j with h | h
    · exact h
    · rw [h, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm j

/-- The same on `C̄`, for the reductions. -/
lemma tpow_phi_uOf_red (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    xF (Cb).atInf ^ m * K.phiInf Cb (LamK C Cb (redBasis q B) (uOf C δ m e)) =
      LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => reflect (m - δ.getD j 0).toNat (uOf C δ m e j)) := by
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set e' : Fin C.n ≃ Fin (Cb).n := finCongr hn.symm
  set u' : Fin (Cb).n → (Kbar q)[X] := fun j' => redK q (uOf C δ m e (e'.symm j'))
  have hδ' : ∀ j' : Fin (Cb).n, δ.getD j' 0 = δ.getD (e'.symm j') 0 := fun j' => rfl
  have hdeg : ∀ j' : Fin (Cb).n, ((u' j').natDegree : ℤ) + δ.getD j' 0 ≤ m := fun j' => by
    rw [hδ']
    rcases natDegree_uOf_le m e (e'.symm j') with h | h
    · have := natDegree_redK_le (q := q) (uOf C δ m e (e'.symm j')); simp only [u']; omega
    · simp only [u', h, redK_zero, Polynomial.natDegree_zero, Nat.cast_zero, zero_add]; exact hm _
  have h1 := tpow_phi_sum hA' m u' hdeg (delta_nonneg hA')
  rw [LamK_eq hn, LamK_eq hnI]
  have hre : (∑ i : Fin C.n, algebraMap (Kbar q)[X] (FF Cb) (redK q (uOf C δ m e i)) *
      (redBasis q B).elemR Cb (finCongr hn.symm i)) =
      ∑ j', algebraMap (Kbar q)[X] (FF Cb) (u' j') * (redBasis q B).elemR Cb j' := by
    rw [← e'.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', Equiv.symm_apply_apply]
    rfl
  rw [hre, h1, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u', Equiv.symm_apply_apply, redK_reflect]
  rfl

/-- Nonzero constants have valuation `1`. -/
lemma val_const_eq_one {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc F) (FF D)] (v : HeightOneSpectrum (K.OC D)) {c : F} (hc : c ≠ 0) :
    v.valuation (FF D) (algebraMap F (FF D) c) = 1 := by
  have hle : ∀ d : F, v.valuation (FF D) (algebraMap F (FF D) d) ≤ 1 := fun d => by
    rw [IsScalarTower.algebraMap_apply F (Polynomial F) (FF D),
      IsScalarTower.algebraMap_apply (Polynomial F) (K.OC D) (FF D)]
    exact v.valuation_le_one _
  refine le_antisymm (hle c) ?_
  have h := hle c⁻¹
  rw [map_inv₀, map_inv₀] at h
  have hne : v.valuation (FF D) (algebraMap F (FF D) c) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero_iff _ (algebraMap F (FF D)).injective]; exact hc
  exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h

lemma place_val_natCast {M : ℕ} (hM : M ≠ 0) (P : K.Place C) : K.Place.val C P (M : FF C) = 1 := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  rcases P with v | w
  · change v.valuation (FF C) (M : FF C) = 1
    rw [← map_natCast (algebraMap ℚ (FF C)) M]; exact val_const_eq_one v hMq
  · change w.1.valuation (FF C.atInf) (K.phiInf C (M : FF C)) = 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ (FF C.atInf)) M]; exact val_const_eq_one w.1 hMq

lemma val_C_red {D : Curve (Kbar q)} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF D)]
    (v : HeightOneSpectrum (K.OC D)) {c : Kbar q} (hc : c ≠ 0) :
    v.valuation (FF D) (algebraMap (Kbar q)[X] (FF D) (Polynomial.C c)) = 1 := by
  rw [show Polynomial.C c = algebraMap (Kbar q) (Kbar q)[X] c from rfl, ← IsScalarTower.algebraMap_apply]
  exact val_const_eq_one v hc

lemma redK_C_natCast (M : ℕ) : redK q (Polynomial.C (M : ℚ)) = Polynomial.C (M : Kbar q) := by
  ext k
  rw [coeff_redK, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma IntP_C_natCast (M : ℕ) : IntP q (Polynomial.C (M : ℚ)) := fun k => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact natCast_mem (Zq q) M
  · exact (Zq q).zero_mem

lemma natCast_Kbar_ne {M : ℕ} (hM : (M : ZMod q) ≠ 0) : (M : Kbar q) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod q) (Kbar q))]; exact (map_ne_zero_iff _ (algebraMap (ZMod q) (Kbar q)).injective).2 hM

lemma valQ_t (Q : HeightOneSpectrum (K.OC C.atInf)) :
    Q.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-(xInf C (placeOf C Q))) := by
  unfold placeOf
  split_ifs with ht
  · exact val_xF_atInf C ⟨Q, ht⟩
  · rw [xInf_inl, neg_zero, WithZero.exp_zero]; exact val_xF_atInf_of_not_mem Q ht

/-- **S5 part (c).** The reduction of a `p`-integral `f ∈ L(m·x_∞ − P)` lies in `L_{C̄}(m·x̄_∞ − redPlace P)`. -/
theorem red_mem_LSpace (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m) (P : K.Place C)
    {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ} (he : ∀ k, e k ∈ Zq q)
    (hf : LamF C B (uOf C δ m e) ∈ K.LSpace C (m • xInf C - Finsupp.single P 1)) :
    LamK C Cb (redBasis q B) (uOf C δ m e) ∈ K.LSpace Cb (m • xInf Cb - redPlace q C B Bi P) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  set u := uOf C δ m e
  have hu : ∀ j, IntP q (u j) := IntP_uOf q m he
  set f := LamF C B u
  set fb := LamK C Cb (redBasis q B) u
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
    · -- `P` finite: `f̄ ∈ redIdeal P`
      obtain ⟨M, hM, c, hc⟩ := exists_int_scale q u hu
      have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
      have hQ : latQ C B c = (M : FF C) * f := by
        rw [show latQ C B c = LamF C B (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) from rfl]
        simp only [hc]
        rw [LamF_smul, algebraMap_C_rat, Rat.cast_natCast]
      have hK : latK q C B c = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C (M : Kbar q)) * fb := by
        rw [latK_eq_LamK]
        simp only [hc]
        rw [LamK_C_mul hn _ (IntP_C_natCast q M) u hu, redK_C_natCast q M]
      have hfv : K.Place.val C (.inl v) f < 1 := by
        refine lt_of_le_of_lt hfP ?_
        rw [Finsupp.smul_apply, xInf_inl, smul_zero, zero_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      obtain ⟨y, hy⟩ : ∃ y : K.OC Cb, (y : FF Cb) = latK q C B c :=
        ⟨⟨latK q C B c, by rw [hK]; exact isIntegral_algebraMap.mul (LamK_isIntegral hfI hn u)⟩, rfl⟩
      have hmem : y ∈ redIdeal q C B (.inl v) := by
        refine Submodule.subset_span ⟨c, ?_, hy⟩
        rw [hQ, Place.val_mul, place_val_natCast hM0, one_mul]; exact hfv
      have hle := intValuation_le_of_mem w (redIdeal_ne_bot q hA hg v) hmem
      have hv : w.valuation (FF Cb) (y : FF Cb) ≤ _ := (HeightOneSpectrum.valuation_of_algebraMap (K := FF Cb) w y).trans_le hle
      have hval : w.valuation (FF Cb) (latK q C B c) = w.valuation (FF Cb) fb := by
        rw [hK, map_mul, val_C_red q w (natCast_Kbar_ne q hM), one_mul]
      have hred : redPlace q C B Bi (.inl v) (.inl w) =
          (Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) : ℤ) := by
        simp only [redPlace, Finsupp.add_apply, factorsFin_inl_apply]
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
    change w.1.valuation (FF (Cb).atInf) (K.phiInf Cb fb) ≤ _
    set vI : Fin C.atInf.n → ℚ[X] := fun j => reflect (m - δ.getD j 0).toNat (u j)
    have hvI : ∀ j, IntP q (vI j) := fun j => IntP_reflect (hu j) _
    have hB := tpow_phi_uOf_red q hA hg m hm e
    have hfI' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
    set L := LamK C.atInf (Cb).atInf (redBasis q Bi) vI
    -- `v(φ̄ f̄) = v(L)·exp(m·e)`
    have hsplit : w.1.valuation (FF (Cb).atInf) (K.phiInf Cb fb) =
        w.1.valuation (FF (Cb).atInf) L * WithZero.exp ((m : ℤ) * eInf Cb w) := by
      have := congrArg (w.1.valuation (FF (Cb).atInf)) hB
      rw [map_mul, map_pow, val_xF_atInf Cb w] at this
      have h1 : WithZero.exp (-(eInf Cb w : ℤ)) ^ m * WithZero.exp ((m : ℤ) * eInf Cb w) = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
        congr 1; simp only [nsmul_eq_mul]; ring
      rw [← this, mul_right_comm, h1, one_mul]
    have hLbound : w.1.valuation (FF (Cb).atInf) L ≤ WithZero.exp (-(redPlace q C B Bi P (.inr w))) := by
      by_cases hP : ∃ Q, placeOf C Q = P
      · obtain ⟨Q, rfl⟩ := hP
        rw [redPlace_placeOf_inr]
        obtain ⟨M, hM, c, hc⟩ := exists_int_scale q vI hvI
        have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
        have hAI := tpow_phi_uOf (Bi := Bi) hA m hm e
        have hQ : latQi C Bi c = (M : FF C.atInf) * (xF C.atInf ^ m * K.phiInf C f) := by
          rw [show latQi C Bi c = LamF C.atInf Bi (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) from rfl]
          simp only [hc]
          rw [LamF_smul, algebraMap_C_rat, Rat.cast_natCast, hAI]
        have hK : latKi q C Bi c = algebraMap (Kbar q)[X] (FF (Cb).atInf) (Polynomial.C (M : Kbar q)) * L := by
          rw [latKi_eq_LamK]
          simp only [hc]
          rw [LamK_C_mul hnI _ (IntP_C_natCast q M) vI hvI, redK_C_natCast q M]
        -- the lattice element vanishes at `P`
        have hval : K.Place.val C (placeOf C Q) ((K.phiInf C).symm (latQi C Bi c)) < 1 := by
          rw [val_placeOf, RingEquiv.apply_symm_apply, hQ, map_mul, map_mul, map_pow, valQ_t, ← val_placeOf]
          have hMv : Q.valuation (FF C.atInf) (M : FF C.atInf) = 1 := by
            rw [← map_natCast (algebraMap ℚ (FF C.atInf)) M]; exact val_const_eq_one Q (by exact_mod_cast hM0)
          rw [hMv, one_mul]
          have hfP' := hfP
          rw [Finsupp.smul_apply, nsmul_eq_mul] at hfP'
          calc WithZero.exp (-(xInf C (placeOf C Q))) ^ m * K.Place.val C (placeOf C Q) f
              ≤ WithZero.exp (-(xInf C (placeOf C Q))) ^ m * WithZero.exp ((m : ℤ) * xInf C (placeOf C Q) - 1) := by
                gcongr
            _ = WithZero.exp (-1) := by
                rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp only [nsmul_eq_mul]; ring
            _ < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
        obtain ⟨y, hy⟩ : ∃ y : K.OC (Cb).atInf, (y : FF (Cb).atInf) = latKi q C Bi c :=
          ⟨⟨latKi q C Bi c, by rw [hK]; exact isIntegral_algebraMap.mul (LamK_isIntegral hfI' hnI vI)⟩, rfl⟩
        have hmem : y ∈ redIdealInf q C Bi (placeOf C Q) := Submodule.subset_span ⟨c, hval, hy⟩
        have hle := intValuation_le_of_mem w.1 (redIdealInf_ne_bot q hA hg Q) hmem
        have hv : w.1.valuation (FF (Cb).atInf) (y : FF (Cb).atInf) ≤ _ :=
          (HeightOneSpectrum.valuation_of_algebraMap (K := FF (Cb).atInf) w.1 y).trans_le hle
        rw [hy, hK, map_mul, val_C_red q w.1 (natCast_Kbar_ne q hM), one_mul] at hv
        exact hv
      · -- `P` has `x = 0`: only integrality is needed
        rcases P with v | w'
        · have hx : algebraMap ℚ[X] (K.OC C) X ∈ v.asIdeal := by
            by_contra hx
            exact hP (exists_placeOf (.inl v) fun v' h => by cases h; exact hx)
          rw [redPlace_inr_of_mem q B v hx, neg_zero, WithZero.exp_zero]
          exact val_le_one_of_isIntegral w.1 (LamK_isIntegral hfI' hnI vI)
        · exact absurd (exists_placeOf (.inr w') fun v' h => by cases h) hP
    rw [hsplit]
    calc w.1.valuation (FF (Cb).atInf) L * WithZero.exp ((m : ℤ) * eInf Cb w)
        ≤ WithZero.exp (-(redPlace q C B Bi P (.inr w))) * WithZero.exp ((m : ℤ) * eInf Cb w) := by gcongr
      _ = _ := by rw [← WithZero.exp_add]; congr 1; ring

end Risch.GC.C5c
