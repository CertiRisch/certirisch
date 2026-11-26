import Risch.G5.K.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# K0-3: `detK` is the determinant (G5 `Det`, over `K`)

`detK` (D.2's Laplace determinant over lists, in `nonWeier5K`) agrees with `Matrix.det` on square
lists: `detK L = det (toMatK k L)` when `L` has `k` rows of length `k`. `main`'s proof, over `K`.
-/

namespace Risch.G5.K

open Risch.GC.K

variable {K : Type} [Field K]

/-- A list matrix as a `k × k` matrix (`sgetK` reads `0` outside the list). -/
def toMatK (k : ℕ) (L : List (List K)) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => sgetK (L.getD i []) j

lemma sget_eraseIdxK (a : List K) (j l : ℕ) (hj : j < a.length) :
    sgetK (a.eraseIdx j) l = sgetK a (if l < j then l else l + 1) := by
  unfold sgetK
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

lemma sum_range_listK (n : ℕ) (f : ℕ → K) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma sign_eqK (j : ℕ) : (if j % 2 = 0 then (1 : K) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.even_iff.1 h)), h.neg_one_pow]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := Nat.odd_iff.1 h; omega)), h.neg_one_pow]

/-- **`detK = det`** on square lists. -/
theorem detK_eq_det_toMatK : ∀ (k : ℕ) (L : List (List K)), L.length = k → (∀ r ∈ L, r.length = k) →
    detK L = (toMatK k L).det
  | 0, [], _, _ => by simp [detK]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], h, _ => by simp at h
  | k + 1, r :: rs, hlen, hrow => by
    have hr : r.length = k + 1 := hrow r List.mem_cons_self
    rw [Matrix.det_succ_row_zero, detK, hr, sum_range_listK]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sign_eqK]
    have hrs : rs.length = k := by simpa using hlen
    rw [detK_eq_det_toMatK k (rs.map fun row => row.eraseIdx j) (by simpa using hrs) ?_]
    · congr 1
      congr 1
      ext a b
      simp only [toMatK, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ,
        List.getD_cons_succ]
      have ha : (a : ℕ) < rs.length := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha,
        List.getElem_map]
      have hrow' : (rs[(a : ℕ)]).length = k + 1 :=
        hrow _ (List.mem_cons_of_mem _ (List.getElem_mem ha))
      rw [sget_eraseIdxK _ _ _ (by rw [hrow']; exact j.2)]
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

end Risch.G5.K
