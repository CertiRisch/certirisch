import Risch.AlgC.M4.P7.TorsionP
import Risch.AlgC.M4.P2.Bridge
import Risch.Run.GcdWitSpec

/-!
# ADR 0062 P7 (C, step 1): the smoothness-certificate producer `smoothCertP` (part 1: list determinants)

A Laplace determinant over lists for any commutative ring (`detR`), equal to `Matrix.det` on square lists
(`detR_eq_det_toMatR`; milestone 2's `detK_eq_det_toMatK` for any commutative ring).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

section ListDet

variable {R : Type*} [CommRing R]

/-- The `j`-th entry, `0` outside the list. -/
def sgetR (a : List R) (k : ℕ) : R := a.getD k 0

/-- **The Laplace determinant over lists**, along the first row. -/
def detR : List (List R) → R
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : R) else -1) * sgetR r j * detR (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

/-- A list matrix as a `k × k` matrix. -/
def toMatR (k : ℕ) (L : List (List R)) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => sgetR (L.getD i []) j

lemma sget_eraseIdxR (a : List R) (j l : ℕ) (hj : j < a.length) :
    sgetR (a.eraseIdx j) l = sgetR a (if l < j then l else l + 1) := by
  unfold sgetR
  by_cases hl : l < (a.eraseIdx j).length
  · rw [List.getD_eq_getElem _ _ hl, List.getElem_eraseIdx]
    rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true hj)] at hl
    split_ifs with h
    · rw [List.getD_eq_getElem]
    · rw [List.getD_eq_getElem]
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true hj)] at hl
    split_ifs with h
    · omega
    · rw [List.getD_eq_default _ _ (by omega)]

lemma sum_range_listR (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma sign_eqR (j : ℕ) : (if j % 2 = 0 then (1 : R) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.even_iff.1 h)), h.neg_one_pow]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := Nat.odd_iff.1 h; omega)), h.neg_one_pow]

/-- **`detR = det`** on square lists. -/
theorem detR_eq_det_toMatR : ∀ (k : ℕ) (L : List (List R)), L.length = k → (∀ r ∈ L, r.length = k) →
    detR L = (toMatR k L).det
  | 0, [], _, _ => by simp [detR]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], h, _ => by simp at h
  | k + 1, r :: rs, hlen, hrow => by
    have hr : r.length = k + 1 := hrow r List.mem_cons_self
    rw [Matrix.det_succ_row_zero, detR, hr, sum_range_listR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sign_eqR]
    have hrs : rs.length = k := by simpa using hlen
    rw [detR_eq_det_toMatR k (rs.map fun row => row.eraseIdx j) (by simpa using hrs) ?_]
    · congr 1
      congr 1
      ext a b
      simp only [toMatR, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ,
        List.getD_cons_succ]
      have ha : (a : ℕ) < rs.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha,
        List.getElem_map]
      have hrow' : (rs[(a : ℕ)]).length = k + 1 :=
        hrow _ (List.mem_cons_of_mem _ (List.getElem_mem ha))
      rw [sget_eraseIdxR _ _ _ (by rw [hrow']; exact j.2)]
      congr 1
      rcases Fin.lt_or_le (b.castSucc) j with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left_of_eq_true _ _ (eq_true (by simpa [Fin.lt_def] using h))]; rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ h, ite_eq_right_of_eq_false _ _ (eq_false (by simp [Fin.le_def] at h; omega))]; rfl
    · intro row hrow2
      simp only [List.mem_map] at hrow2
      obtain ⟨r', hr', rfl⟩ := hrow2
      have := hrow r' (List.mem_cons_of_mem _ hr')
      rw [List.length_eraseIdx, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      omega

end ListDet

section Div

open Polynomial CompPoly Risch.AlgC.M4.P2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `y^m · c · L`. -/
def shiftScaleL (m : ℕ) (c : Poly K) (L : List (Poly K)) : List (Poly K) :=
  List.replicate m 0 ++ L.map (c * ·)

/-- `a − b`. -/
def subL (a b : List (Poly K)) : List (Poly K) := addL a (b.map (- ·))

lemma getD_replicate_append (m : ℕ) (L : List (Poly K)) (i : ℕ) :
    (List.replicate m (0 : Poly K) ++ L).getD i 0 = if i < m then 0 else L.getD (i - m) 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_replicate, h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simpa using h)]
    simp

lemma bivL_shiftScaleL (m : ℕ) (c : Poly K) (L : List (Poly K)) :
    bivL (shiftScaleL m c L) = Polynomial.C (CPolynomial.toPoly c) * X ^ m * bivL L := by
  ext1 i
  rw [coeff_bivL, shiftScaleL, getD_replicate_append, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · omega
  · simp
  · rw [coeff_bivL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases h : L[i - m]? with _ | x <;> simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero]
  · omega

lemma bivL_subL (a b : List (Poly K)) : bivL (subL a b) = bivL a - bivL b := by
  rw [subL, bivL_addL, sub_eq_add_neg]
  congr 1
  ext1 i
  rw [coeff_neg, coeff_bivL, coeff_bivL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rcases b[i]? with _ | x
  · simp [CPolynomial.toPoly_zero]
  · simp [CPolynomial.toPoly_neg]

lemma bivL_take (L : List (Poly K)) (k : ℕ) (h : ∀ i, k ≤ i → L.getD i 0 = 0) : bivL (L.take k) = bivL L := by
  ext1 i
  rw [coeff_bivL, coeff_bivL, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD]
  · rw [h i (by omega)]; simp

/-- **Division by a monic `F` of `y`-degree `n`**, on lists: `(quotient, remainder)`. -/
def divModL (n : ℕ) (F : List (Poly K)) : ℕ → List (Poly K) → List (Poly K) × List (Poly K)
  | 0, A => ([], A)
  | fuel + 1, A =>
    if A.length ≤ n then ([], A) else
      let k := A.length - 1
      let c := A.getD k 0
      let A' := (subL A (shiftScaleL (k - n) c F)).take k
      let QR := divModL n F fuel A'
      (addL QR.1 (shiftScaleL (k - n) c [1]), QR.2)

lemma bivL_nil : bivL ([] : List (Poly K)) = 0 := by simp [bivL]

lemma bivL_single_one : bivL ([1] : List (Poly K)) = 1 := by simp [bivL, CPolynomial.toPoly_one]

/-- **`divModL` divides.** -/
theorem divModL_spec (n : ℕ) (F : List (Poly K)) (hFl : F.length = n + 1) (hFm : F.getD n 0 = 1) :
    ∀ (fuel : ℕ) (A : List (Poly K)), A.length ≤ fuel + n →
      bivL A = bivL (divModL n F fuel A).1 * bivL F + bivL (divModL n F fuel A).2 ∧
        (divModL n F fuel A).2.length ≤ n
  | 0, A, hA => ⟨by simp [divModL, bivL_nil], by simpa [divModL] using hA⟩
  | fuel + 1, A, hA => by
    by_cases h : A.length ≤ n
    · simp [divModL, h, bivL_nil]
    simp only [divModL, h, if_false]
    set k := A.length - 1 with hk
    set c := A.getD k 0
    set D := subL A (shiftScaleL (k - n) c F) with hD
    have hDb : bivL D = bivL A - Polynomial.C (CPolynomial.toPoly c) * X ^ (k - n) * bivL F := by
      rw [hD, bivL_subL, bivL_shiftScaleL]
    have hDz : ∀ i, k ≤ i → D.getD i 0 = 0 := by
      intro i hi
      have hc := congrArg (fun P => P.coeff i) hDb
      rw [coeff_bivL, coeff_sub, coeff_bivL, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_bivL] at hc
      apply (CPolynomial.toPoly_eq_zero_iff _).1
      rw [hc]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [if_pos (by omega), show k - (k - n) = n by omega, hFm, CPolynomial.toPoly_one, mul_one]
        simp [c]
      · rw [List.getD_eq_default _ _ (by omega), if_pos (by omega),
          List.getD_eq_default _ _ (by omega)]
        simp [CPolynomial.toPoly_zero]
    have hlen : (D.take k).length ≤ fuel + n := by
      rw [List.length_take]; omega
    obtain ⟨ih1, ih2⟩ := divModL_spec n F hFl hFm fuel (D.take k) hlen
    refine ⟨?_, ih2⟩
    rw [bivL_take D k hDz, hDb] at ih1
    rw [bivL_addL, bivL_shiftScaleL, bivL_single_one, mul_one]
    linear_combination ih1

end Div

end Risch.AlgC.M4.P7
