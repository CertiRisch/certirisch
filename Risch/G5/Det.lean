import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# ADR 0038 G5b: `detQ` is the determinant

`detQ` (G5-D4's Laplace determinant over lists, in `nonWeier5`) agrees with `Matrix.det` on square
lists: `detQ L = det (toMatQ k L)` when `L` has `k` rows of length `k`.
-/

namespace Risch.G5

/-- A list matrix as a `k × k` matrix (`sget` reads `0` outside the list). -/
def toMatQ (k : ℕ) (L : List (List ℚ)) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => sget (L.getD i []) j

lemma sget_eraseIdx (a : List ℚ) (j l : ℕ) (hj : j < a.length) :
    sget (a.eraseIdx j) l = sget a (if l < j then l else l + 1) := by
  unfold sget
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

lemma sum_range_list (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma sign_eq (j : ℕ) : (if j % 2 = 0 then (1 : ℚ) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.even_iff.1 h)), h.neg_one_pow]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := Nat.odd_iff.1 h; omega)), h.neg_one_pow]

/-- **`detQ = det`** on square lists. -/
theorem detQ_eq_det : ∀ (k : ℕ) (L : List (List ℚ)), L.length = k → (∀ r ∈ L, r.length = k) →
    detQ L = (toMatQ k L).det
  | 0, [], _, _ => by simp [detQ]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], h, _ => by simp at h
  | k + 1, r :: rs, hlen, hrow => by
    have hr : r.length = k + 1 := hrow r List.mem_cons_self
    rw [Matrix.det_succ_row_zero, detQ, hr, sum_range_list]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sign_eq]
    have hrs : rs.length = k := by simpa using hlen
    rw [detQ_eq_det k (rs.map fun row => row.eraseIdx j) (by simpa using hrs) ?_]
    · congr 1
      congr 1
      ext a b
      simp only [toMatQ, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ,
        List.getD_cons_succ]
      have ha : (a : ℕ) < rs.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha,
        List.getElem_map]
      have hrow' : (rs[(a : ℕ)]).length = k + 1 :=
        hrow _ (List.mem_cons_of_mem _ (List.getElem_mem ha))
      rw [sget_eraseIdx _ _ _ (by rw [hrow']; exact j.2)]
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

end Risch.G5
