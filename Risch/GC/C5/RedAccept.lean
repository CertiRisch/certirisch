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

end Risch.GC.C5
