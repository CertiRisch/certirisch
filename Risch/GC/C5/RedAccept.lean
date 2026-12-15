import Risch.GC.C5.RedCheck

/-!
# ADR 0065 C5a-S2: `checkMax`, the curve at infinity, `deltaRelJ` and `checkAccept` transfer to `𝔽_q`
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma coeff_rc (a : Poly ℚ) (i : ℕ) : (rc q a).coeff i = (((a.coeff i : ℚ)) : ZMod q) := by
  rw [CPolynomial.coeff_toPoly, tp_rc, coeff_rPoly, CPolynomial.coeff_toPoly]

lemma natDegree_rc_le (a : Poly ℚ) : (rc q a).natDegree ≤ a.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, tp_rc]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  rw [coeff_rPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hi, Rat.cast_zero]

/-- With a `q`-unit leading coefficient, reduction keeps the degree (and nonzeroness). -/
lemma natDegree_rc_eq {a : Poly ℚ} (hlc : (((tp a).leadingCoeff : ℚ) : ZMod q) ≠ 0) :
    (rc q a).natDegree = a.natDegree := by
  refine le_antisymm (natDegree_rc_le q a) ?_
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, tp_rc]
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_rPoly]; exact hlc

lemma rc_ne_zero {a : Poly ℚ} (hlc : (((tp a).leadingCoeff : ℚ) : ZMod q) ≠ 0) : rc q a ≠ 0 := by
  intro h0
  have := congrArg (fun p => (tp p).leadingCoeff) h0
  simp only [CPolynomial.toPoly_zero, Polynomial.leadingCoeff_zero, tp_rc] at this
  apply hlc
  have hd := natDegree_rc_eq q hlc
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, tp_rc] at hd
  rw [Polynomial.leadingCoeff, hd, coeff_rPoly] at this
  exact this

lemma recip_rc (a : Poly ℚ) (k : ℕ) : recip (rc q a) k = rc q (recip a k) := by
  apply CPolynomial.toPoly_injective
  rw [tp_rc, Risch.GC.K.toPoly_recip, Risch.GC.K.toPoly_recip]
  ext i
  rw [coeff_rPoly, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  split_ifs
  · rw [← CPolynomial.coeff_toPoly, coeff_rc, CPolynomial.coeff_toPoly]
  · rw [Rat.cast_zero]

/-- The curve's leading coefficients are `q`-units (D3 v2). -/
def LcUnit (C : Curve ℚ) : Prop := ∀ a ∈ C.low, a ≠ 0 → (((tp a).leadingCoeff : ℚ) : ZMod q) ≠ 0

lemma getD_rcL0 (u : List (Poly ℚ)) (i : ℕ) : (rcL q u).getD i 0 = rc q (u.getD i 0) := lget_rcL q u i

lemma infExp_rc {C : Curve ℚ} (hlc : LcUnit q C) : (rcC q C).infExp = C.infExp := by
  simp only [Curve.infExp, rcC, getD_rcL0]
  congr 1; funext acc i
  by_cases h0 : C.low.getD i 0 = 0
  · have h0' := h0
    simp only [List.getD_eq_getElem?_getD] at h0' ⊢
    simp [h0', rc_zero]
  · have hmem : C.low.getD i 0 ∈ C.low := by
      rw [List.getD_eq_getElem?_getD]
      cases h : C.low[i]? with
      | none => exact absurd (by simp [List.getD_eq_getElem?_getD, h]) h0
      | some x => simpa using List.mem_of_getElem? h
    have hu := hlc _ hmem h0
    have hr0 : rc q (C.low.getD i 0) ≠ 0 := rc_ne_zero q hu
    simp only [beq_iff_eq, h0, hr0, if_false, natDegree_rc_eq q hu]

lemma atInf_rc {C : Curve ℚ} (hlc : LcUnit q C) : (rcC q C).atInf = rcC q C.atInf := by
  have hE := infExp_rc q hlc
  unfold Curve.atInf
  rw [hE]
  simp only [rcC, rcL, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, getD_rcL0, recip_rc]

lemma IC_atInf {C : Curve ℚ} (hC : IC q C) : IC q C.atInf := by
  intro x hx
  simp only [Curve.atInf, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  have hm : C.low.getD i 0 ∈ PI q := lget_mem q hC i
  refine mem_PI_of_coeff q fun j => ?_
  rw [Risch.GC.K.toPoly_recip, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact coeff_mem_of_PI q hm _
  · exact (Zq q).zero_mem

/-- `recip a (k + m) = X^m · recip a k` when `deg a ≤ k`. -/
lemma recip_shift {F : Type} [Field F] [DecidableEq F] (a : Poly F) {k : ℕ} (ha : a.natDegree ≤ k) (m : ℕ) :
    recip a (k + m) = pXK ^ m * recip a k := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, Risch.GC.pXK, CPolynomial.X_toPoly, Risch.GC.K.toPoly_recip,
    Risch.GC.K.toPoly_recip]
  have hdeg : ∀ j, k < j → (tp a).coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
  ext i
  rw [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h1 : i < k + m + 1
  · rw [if_pos h1]
    by_cases h2 : m ≤ i
    · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2]; exact hdeg _ (by omega)
  · rw [if_neg h1]
    split_ifs with h2 h3
    · omega
    · rfl
    · rfl

lemma recip_mem {a : Poly ℚ} (ha : a ∈ PI q) (k : ℕ) : recip a k ∈ PI q := by
  refine mem_PI_of_coeff q fun j => ?_
  rw [Risch.GC.K.toPoly_recip, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact coeff_mem_of_PI q ha _
  · exact (Zq q).zero_mem

lemma X_mem (k : ℕ) : (pXK : Poly ℚ) ^ k ∈ PI q := by
  refine (PI q).pow_mem ((mem_PI q).2 ⟨Polynomial.X, ?_⟩) k
  rw [Risch.GC.pXK, CPolynomial.X_toPoly]; exact lift_X q

lemma rc_X (k : ℕ) : rc q ((pXK : Poly ℚ) ^ k) = (pXK : Poly (ZMod q)) ^ k := by
  rw [rc_pow q ((mem_PI q).2 ⟨Polynomial.X, by rw [Risch.GC.pXK, CPolynomial.X_toPoly]; exact lift_X q⟩)]
  congr 1
  apply CPolynomial.toPoly_injective
  rw [tp_rc]; simp only [Risch.GC.pXK, CPolynomial.X_toPoly]
  ext i; rw [coeff_rPoly, Polynomial.coeff_X, Polynomial.coeff_X]; split_ifs <;> simp

lemma le_foldl_maxN : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun x h => absurd h List.not_mem_nil⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_maxN l (max a b)
    refine ⟨(le_max_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

lemma foldl_max_mono : ∀ (l l' : List ℕ) (a a' : ℕ), l.length = l'.length → a' ≤ a →
    (∀ i (h : i < l.length) (h' : i < l'.length), l'[i] ≤ l[i]) → l'.foldl max a' ≤ l.foldl max a
  | [], [], _, _, _, ha, _ => ha
  | x :: l, y :: l', a, a', hl, ha, h => by
    simp only [List.foldl_cons]
    exact foldl_max_mono l l' _ _ (by simpa using hl) (max_le_max ha (h 0 (by simp) (by simp)))
      fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi')
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- **`deltaRelJ` transfers** (its `N` may drop under reduction; both sides scale by the same power of `t`). -/
lemma deltaRelJ_rc {E n : ℕ} {num : List (Poly ℚ)} {den : Poly ℚ} {numi : List (Poly ℚ)} {deni : Poly ℚ} {δ : ℤ}
    (hnum : IL q num) (hden : den ∈ PI q) (hnumi : IL q numi) (hdeni : deni ∈ PI q)
    (h : Risch.GC.AC.deltaRelJ E n num den numi deni δ = true) :
    Risch.GC.AC.deltaRelJ E n (rcL q num) (rc q den) (rcL q numi) (rc q deni) δ = true := by
  unfold Risch.GC.AC.deltaRelJ at h ⊢
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h ⊢
  set N := (num.map (·.natDegree)).foldl max den.natDegree
  set N' := ((rcL q num).map (·.natDegree)).foldl max (rc q den).natDegree
  have hNN : N' ≤ N := foldl_max_mono _ _ _ _ (by simp) (natDegree_rc_le q den) fun i h h' => by
    simp only [List.getElem_map, rcL]; exact natDegree_rc_le q _
  have hdegx : ∀ r, (lget (rcL q num) r).natDegree ≤ N' := fun r => by
    rw [lget, List.getD_eq_getElem?_getD]
    cases hx : (rcL q num)[r]? with
    | none => simp only [Option.getD_none]; rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero]; simp
    | some x => exact (le_foldl_maxN _ _).2 _ (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩)
  have hdegd : (rc q den).natDegree ≤ N' := (le_foldl_maxN _ _).1
  intro r hr
  have hq := congrArg (rc q) (h r hr)
  rw [rc_mul q ((PI q).mul_mem (recip_mem q (lget_mem q hnum r) N) hdeni) (X_mem q _),
    rc_mul q (recip_mem q (lget_mem q hnum r) N) hdeni, rc_mul q ((PI q).mul_mem (lget_mem q hnumi r)
      (recip_mem q hden N)) (X_mem q _), rc_mul q (lget_mem q hnumi r) (recip_mem q hden N), rc_X, rc_X,
    ← recip_rc, ← recip_rc, ← lget_rcL, ← lget_rcL] at hq
  rw [show N = N' + (N - N') by omega, recip_shift _ (hdegx r), recip_shift _ hdegd] at hq
  apply CPolynomial.toPoly_injective
  have ht := congrArg CPolynomial.toPoly hq
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, Risch.GC.pXK, CPolynomial.X_toPoly] at ht ⊢
  have hX : (Polynomial.X : (ZMod q)[X]) ^ (N - N') ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX
  linear_combination ht

end Risch.GC.C5
