import Risch.GC.K.Defs
import Risch.GC.Round2

/-!
# General curves: from the checker's lists to Mathlib (ADR 0025, stage G1b)

The computable checker `checkMaxAt` (G1-E4) works with lists of `Poly ℚ`: polynomials in `y` as
coefficient lists (`ladd`, `lscale`, `lmul`, `yreduce`, `leqN`) and matrices as row lists (`mmul`,
`mdet`, `meq`). This file reads them as Mathlib objects:
* `toPolyY u : K[X][X]`, the polynomial in `y` with coefficients `toPoly uᵢ`, and its laws;
* `yval C u : FF C`, its value at `y` (and `yreduce` preserves it);
* `mdet` is `Matrix.det` (Laplace expansion along the first row).
-/

open Polynomial CompPoly

set_option linter.unusedSectionVars false

namespace Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Polynomials in `y` -/

/-- The list `u` as a polynomial in `y` over `ℚ[x]`. -/
noncomputable def toPolyY (u : List (Poly K)) : (Polynomial K)[X] :=
  ∑ i ∈ Finset.range u.length, Polynomial.C (CPolynomial.toPoly (lget u i)) * Polynomial.X ^ i

lemma lget_eq_zero {u : List (Poly K)} {i : ℕ} (h : u.length ≤ i) : lget u i = 0 := by
  rw [lget, List.getD_eq_default _ _ h]

lemma coeff_toPolyY (u : List (Poly K)) (i : ℕ) : (toPolyY u).coeff i = CPolynomial.toPoly (lget u i) := by
  simp only [toPolyY, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [lget_eq_zero (by simpa using h)]; exact (CPolynomial.toPoly_zero).symm

lemma toPolyY_ext {u v : List (Poly K)} (h : ∀ i, lget u i = lget v i) : toPolyY u = toPolyY v := by
  ext i : 1; rw [coeff_toPolyY, coeff_toPolyY, h]

lemma lget_ladd (u v : List (Poly K)) (i : ℕ) : lget (ladd u v) i = lget u i + lget v i := by
  by_cases hi : i < max u.length v.length
  · simp [ladd, lget, List.getD_eq_getElem?_getD, hi]
  · rw [lget_eq_zero (by simp [ladd]; omega), lget_eq_zero (by omega), lget_eq_zero (by omega),
      add_zero]

lemma toPolyY_ladd (u v : List (Poly K)) : toPolyY (ladd u v) = toPolyY u + toPolyY v := by
  ext i : 1; rw [Polynomial.coeff_add, coeff_toPolyY, coeff_toPolyY, coeff_toPolyY, lget_ladd,
    CPolynomial.toPoly_add]

lemma lget_lscale (a : (Poly K)) (u : List (Poly K)) (i : ℕ) : lget (lscale a u) i = a * lget u i := by
  by_cases hi : i < u.length
  · simp [lscale, lget, List.getD_eq_getElem?_getD, hi]
  · rw [lget_eq_zero (by simp [lscale]; omega), lget_eq_zero (by omega), mul_zero]

lemma toPolyY_lscale (a : (Poly K)) (u : List (Poly K)) :
    toPolyY (lscale a u) = Polynomial.C (CPolynomial.toPoly a) * toPolyY u := by
  ext i : 1; rw [Polynomial.coeff_C_mul, coeff_toPolyY, coeff_toPolyY, lget_lscale,
    CPolynomial.toPoly_mul]

lemma lget_lmul (u v : List (Poly K)) (k : ℕ) :
    lget (lmul u v) k = ((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum := by
  by_cases hk : k < u.length + v.length - 1
  · simp [lmul, lget, List.getD_eq_getElem?_getD, hk]
  · rw [lget_eq_zero (by simp [lmul]; omega)]
    symm
    rw [list_sum_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    by_cases hu : i < u.length
    · rw [lget_eq_zero (u := v) (i := k - i) (by omega), mul_zero]
    · rw [lget_eq_zero (u := u) (by omega), zero_mul]

lemma toPolyY_lmul (u v : List (Poly K)) : toPolyY (lmul u v) = toPolyY u * toPolyY v := by
  ext k : 1
  rw [coeff_toPolyY, lget_lmul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (toPolyY u).coeff i * (toPolyY v).coeff j), toPoly_list_sum, List.map_map,
    list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [coeff_toPolyY, CPolynomial.toPoly_mul]

lemma toPolyY_eq_of_leqN {n : ℕ} {u v : List (Poly K)} (h : leqN n u v = true) : toPolyY u = toPolyY v := by
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, hu⟩, hv⟩ := h
  refine toPolyY_ext fun i => ?_
  by_cases hi : i < n
  · exact h1 i hi
  · rw [lget_eq_zero (by omega), lget_eq_zero (by omega)]

/-- The `j`-th coefficient of `f` (`j < n`: `low_j`; `j = n`: `1`). -/
lemma coeff_toPoly_curve (C : Curve K) (hv : C.low.length = C.n) (j : ℕ) :
    C.toPoly.coeff j = if j = C.n then 1 else CPolynomial.toPoly (lget C.low j) := by
  simp only [Curve.toPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j = C.n
  · subst hj; simp
  · by_cases hj' : j < C.n
    · simp [hj, hj', lget]
    · rw [if_neg hj, if_neg (by simpa using hj'), if_neg hj, lget_eq_zero (by omega),
        CPolynomial.toPoly_zero, zero_add]

lemma natDegree_curve (C : Curve K) (hv : C.low.length = C.n) : C.toPoly.natDegree = C.n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeff_toPoly_curve C hv]; simp)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_toPoly_curve C hv, if_neg (by norm_cast at hj ⊢; omega), lget_eq_zero (by norm_cast at hj; omega),
    CPolynomial.toPoly_zero]

/-- One reduction step of `yreduce`. -/
def yrStep (n : ℕ) (low w : List (Poly K)) : List (Poly K) :=
  let d := w.length - 1
  let c := lget w d
  ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))

lemma yreduce_eq (n : ℕ) (low u : List (Poly K)) :
    yreduce n low u = (List.range n).map (lget ((List.range (u.length - n)).foldl
      (fun w _ => yrStep n low w) u)) := rfl

lemma length_yrStep (C : Curve K) (hv : C.low.length = C.n) (w : List (Poly K)) (hw : C.n + 1 ≤ w.length) :
    (yrStep C.n C.low w).length = w.length - 1 := by
  simp [yrStep, ladd, hv]; omega

/-- A step subtracts `c · y^(d−n) · f`. -/
lemma toPolyY_yrStep (C : Curve K) (hv : C.low.length = C.n) (w : List (Poly K)) (hw : C.n + 1 ≤ w.length) :
    toPolyY (yrStep C.n C.low w) = toPolyY w -
      Polynomial.C (CPolynomial.toPoly (lget w (w.length - 1))) *
        Polynomial.X ^ (w.length - 1 - C.n) * C.toPoly := by
  set d := w.length - 1
  ext j : 1
  rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    coeff_toPolyY, coeff_toPolyY]
  simp only [yrStep]
  rw [lget_ladd]
  have htake : lget (w.take d) j = if j < d then lget w j else 0 := by
    split_ifs with hj
    · simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, hj]
    · exact lget_eq_zero (by simp; omega)
  have happ : lget (List.replicate (d - C.n) 0 ++ C.low.map fun a => -(lget w d * a)) j =
      if d - C.n ≤ j ∧ j < d then -(lget w d * lget C.low (j - (d - C.n))) else 0 := by
    split_ifs with hj
    · have hidx : j - (d - C.n) < C.low.length := by omega
      simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by simp; omega : (List.replicate (d - C.n) (0 : (Poly K))).length ≤ j), List.length_replicate,
        List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
    · by_cases hlt : j < d - C.n
      · simp [lget, List.getD_eq_getElem?_getD, List.getElem?_append_left
          (by simp; omega : j < (List.replicate (d - C.n) (0 : (Poly K))).length), hlt]
      · exact lget_eq_zero (by simp [hv]; omega)
  rw [htake, happ]
  by_cases hj : j < d
  · rw [if_pos hj]
    by_cases hj2 : d - C.n ≤ j
    · rw [if_pos ⟨hj2, hj⟩, if_pos hj2, coeff_toPoly_curve C hv, if_neg (by omega),
        CPolynomial.toPoly_add, CPolynomial.toPoly_neg, CPolynomial.toPoly_mul]
      ring
    · rw [if_neg (by omega), if_neg hj2, CPolynomial.toPoly_add, CPolynomial.toPoly_zero]; ring
  · by_cases hjd : j = d
    · subst hjd
      rw [if_neg (lt_irrefl _), if_neg (by omega), if_pos (by omega), coeff_toPoly_curve C hv,
        if_pos (by omega), CPolynomial.toPoly_add, CPolynomial.toPoly_zero]
      ring
    · rw [if_neg hj, if_neg (by omega), CPolynomial.toPoly_add, CPolynomial.toPoly_zero,
        lget_eq_zero (by omega), CPolynomial.toPoly_zero]
      by_cases h3 : w.length - 1 - C.n ≤ j
      · rw [if_pos h3, Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := C.toPoly) (by rw [natDegree_curve C hv]; omega)]
        ring
      · rw [if_neg h3]; ring

/-! ## Values at `y` in the function field -/

section Values

variable (C : Curve K)

/-- The value of the list `u` at `y` in `FF C`. -/
noncomputable def yval (u : List (Poly K)) : FF C :=
  (toPolyY u).eval₂ (algebraMap (Polynomial K) (FF C)) (yF C)

lemma eval₂_curve_yF : C.toPoly.eval₂ (algebraMap (Polynomial K) (FF C)) (yF C) = 0 := by
  have h := AdjoinRoot.eval₂_root C.toPolyK
  rw [Curve.toPolyK, Polynomial.eval₂_map] at h
  rw [IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) (FF C)]
  exact h

lemma yval_ladd (u v : List (Poly K)) : yval C (ladd u v) = yval C u + yval C v := by
  simp [yval, toPolyY_ladd, Polynomial.eval₂_add]

lemma yval_lscale (a : (Poly K)) (u : List (Poly K)) :
    yval C (lscale a u) = algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly a) * yval C u := by
  simp [yval, toPolyY_lscale, Polynomial.eval₂_mul, Polynomial.eval₂_C]

lemma yval_lmul (u v : List (Poly K)) : yval C (lmul u v) = yval C u * yval C v := by
  simp [yval, toPolyY_lmul, Polynomial.eval₂_mul]

lemma yval_eq_of_leqN {n : ℕ} {u v : List (Poly K)} (h : leqN n u v = true) : yval C u = yval C v := by
  simp [yval, toPolyY_eq_of_leqN h]

lemma yval_yrStep (hv : C.low.length = C.n) (w : List (Poly K)) (hw : C.n + 1 ≤ w.length) :
    yval C (yrStep C.n C.low w) = yval C w := by
  simp [yval, toPolyY_yrStep C hv w hw, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    eval₂_curve_yF]

lemma foldl_range_succ_const {α : Type*} (g : α → α) (w : α) (k : ℕ) :
    (List.range (k + 1)).foldl (fun w _ => g w) w = (List.range k).foldl (fun w _ => g w) (g w) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]

lemma yval_fold (hv : C.low.length = C.n) :
    ∀ k (w : List (Poly K)), w.length = C.n + k →
      yval C ((List.range k).foldl (fun w _ => yrStep C.n C.low w) w) = yval C w ∧
        ((List.range k).foldl (fun w _ => yrStep C.n C.low w) w).length = C.n := by
  intro k
  induction k with
  | zero => intro w hw; simp [hw]
  | succ k ih =>
    intro w hw
    rw [foldl_range_succ_const]
    obtain ⟨h1, h2⟩ := ih (yrStep C.n C.low w) (by rw [length_yrStep C hv w (by omega)]; omega)
    exact ⟨h1.trans (yval_yrStep C hv w (by omega)), h2⟩

lemma toPolyY_trunc (n : ℕ) (w : List (Poly K)) (hw : w.length ≤ n) :
    toPolyY ((List.range n).map (lget w)) = toPolyY w := by
  refine toPolyY_ext fun i => ?_
  by_cases hi : i < n
  · simp [lget, List.getD_eq_getElem?_getD, hi]
  · rw [lget_eq_zero (by simpa using hi), lget_eq_zero (by omega)]

/-- `yreduce` preserves the value at `y`. -/
lemma yval_yreduce (hv : C.low.length = C.n) (u : List (Poly K)) :
    yval C (yreduce C.n C.low u) = yval C u := by
  rw [yreduce_eq]
  by_cases hu : u.length ≤ C.n
  · rw [show u.length - C.n = 0 by omega, List.range_zero, List.foldl_nil]
    simp [yval, toPolyY_trunc C.n u hu]
  · obtain ⟨h1, h2⟩ := yval_fold C hv (u.length - C.n) u (by omega)
    simp only [yval] at h1 ⊢
    rw [toPolyY_trunc C.n _ h2.le, h1]

end Values

/-! ## Matrices -/

/-- The list matrix `A` as a Mathlib matrix (entries `toPoly`). -/
noncomputable def toMat (A : Mat K) (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial K) :=
  Matrix.of fun i j => CPolynomial.toPoly (mget A i j)

lemma mget_mmul (A B : Mat K) (r s c i j : ℕ) (hi : i < r) (hj : j < c) :
    mget (mmul A B r s c) i j = ((List.range s).map fun t => mget A i t * mget B t j).sum := by
  simp [mmul, mget, hi, hj]

lemma toMat_mmul (A B : Mat K) (n : ℕ) : toMat (mmul A B n n n) n = toMat A n * toMat B n := by
  refine Matrix.ext fun i j => ?_
  simp only [toMat, Matrix.of_apply, Matrix.mul_apply]
  rw [mget_mmul A B n n n i j i.2 j.2, toPoly_list_sum, List.map_map, list_sum_range]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul]
  exact (Fin.sum_univ_eq_sum_range (fun t => CPolynomial.toPoly (mget A i t) *
    CPolynomial.toPoly (mget B t j)) n).symm

lemma toMat_eq_of_meq {A B : Mat K} {n : ℕ} (h : meq A B n n = true) : toMat A n = toMat B n := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine Matrix.ext fun i j => ?_; simp [toMat, h i i.2 j j.2]

lemma toMat_mid (n : ℕ) : toMat (mid n : Mat K) n = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [toMat, Matrix.of_apply, Matrix.one_apply, mid, mget]
  simp [i.2, j.2, Fin.ext_iff]
  split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]

/-- Laplace expansion: `detAux` is the determinant of the rows × columns submatrix. -/
lemma toPoly_detAux (a : ℕ → ℕ → (Poly K)) :
    ∀ (k : ℕ) (rows cols : List ℕ), rows.length = k → cols.length = k →
      CPolynomial.toPoly (detAux a rows cols) =
        Matrix.det (Matrix.of fun (i j : Fin k) =>
          CPolynomial.toPoly (a (rows.getD i 0) (cols.getD j 0))) := by
  intro k
  induction k with
  | zero =>
    intro rows cols hr _
    rw [List.length_eq_zero_iff.1 hr]
    simp [detAux, CPolynomial.toPoly_one]
  | succ k ih =>
    intro rows cols hr hc
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    rw [Matrix.det_succ_row_zero, detAux, toPoly_list_sum, List.map_map, list_sum_range, hc]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj : (cols.eraseIdx j).length = k := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    simp only [Function.comp_apply, CPolynomial.toPoly_mul]
    rw [ih rs (cols.eraseIdx j) (by simpa using hr) hcj]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.val_zero, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ]
    congr 1
    · congr 1
      split_ifs with hj
      · rw [CPolynomial.toPoly_one, (Nat.even_iff.mpr hj).neg_one_pow]
      · rw [CPolynomial.toPoly_neg, CPolynomial.toPoly_one,
          (Nat.odd_iff.mpr (by omega) : Odd (j : ℕ)).neg_one_pow]
    · congr 1
      refine Matrix.ext fun i l => ?_
      simp only [Matrix.of_apply]
      congr 2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc]
      split_ifs <;> simp_all [Fin.succ]

lemma toPoly_mdet (A : Mat K) (n : ℕ) : CPolynomial.toPoly (mdet A n) = (toMat A n).det := by
  rw [mdet, toPoly_detAux _ n _ _ (by simp) (by simp)]
  congr 1; refine Matrix.ext fun i j => ?_; simp [toMat, List.getD_eq_getElem?_getD]

/-- A rectangular list matrix as a Mathlib matrix. -/
noncomputable def toMatR (A : Mat K) (r c : ℕ) : Matrix (Fin r) (Fin c) (Polynomial K) :=
  Matrix.of fun i j => CPolynomial.toPoly (mget A i j)

lemma toMatR_mmul (A B : Mat K) (r s c : ℕ) :
    toMatR (mmul A B r s c) r c = toMatR A r s * toMatR B s c := by
  refine Matrix.ext fun i j => ?_
  simp only [toMatR, Matrix.of_apply, Matrix.mul_apply]
  rw [mget_mmul A B r s c i j i.2 j.2, toPoly_list_sum, List.map_map, list_sum_range]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul]
  exact (Fin.sum_univ_eq_sum_range (fun t => CPolynomial.toPoly (mget A i t) *
    CPolynomial.toPoly (mget B t j)) s).symm

lemma toMatR_eq_of_meq {A B : Mat K} {r c : ℕ} (h : meq A B r c = true) :
    toMatR A r c = toMatR B r c := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine Matrix.ext fun i j => ?_; simp [toMatR, h i i.2 j j.2]

end Risch.GC.K
