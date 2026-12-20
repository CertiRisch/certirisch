import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.List.GetD
import Risch.Lint.DroppedHyp

/-!
# ADR 0062 §2.26 (P4-D2a, signed off 2026-12-10): a Gaussian-elimination determinant over any field

`detGE k L` computes the determinant of a `k × k` list matrix by Gaussian elimination: pivot on the first row with a
nonzero head, clear the rest of column 0, and recurse on the minor. It costs `O(k³)` field operations, against the
`k!` of a Laplace expansion (`Risch.GC.mdet`, `Risch.G5.detQ`).

- `detGE_eq`: `detGE k L = det (toMatL k L)` when `L` has `k` rows of length `k`, over any field.
- `resGE f g m n`: the determinant of the Sylvester matrix of the coefficient functions `f`, `g`;
  `resGE_eq`: `resGE p.coeff q.coeff m n = p.resultant q m n` (Mathlib's resultant), over any field.

Named `detGE`, not `detQ` as in §2.26.2, because `Risch.G5.detQ` (a Laplace determinant over `ℚ`) exists.
-/

namespace Risch.GC

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The entry `(i, j)` of a list matrix (`0` outside the list). -/
def lmat (L : List (List K)) (i j : ℕ) : K := (L.getD i []).getD j 0

/-- A list matrix as a `k × k` matrix. -/
def toMatL (k : ℕ) (L : List (List K)) : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => lmat L i j

/-- Clear the head of `r` with the pivot row `p`, and drop column `0`: `r.tail − (r₀/p₀)·p.tail`. -/
def elimRow (p r : List K) : List K :=
  List.zipWith (fun u v => u - r.headD 0 / p.headD 0 * v) r.tail p.tail

/-- **P4-D2a. The determinant by Gaussian elimination**, pivoting on the first row with a nonzero head. -/
def detGE : ℕ → List (List K) → K
  | 0, _ => 1
  | k + 1, L =>
    match L.findIdx? (fun r => r.headD 0 != 0) with
    | none => 0
    | some i => (-1) ^ i * (L.getD i []).headD 0 * detGE k ((L.eraseIdx i).map (elimRow (L.getD i [])))

/-- The Sylvester matrix of `f`, `g` (coefficient functions) with sizes `m`, `n`, as a list matrix: column `j < m`
holds `g` shifted by `j`, column `m + j₁` holds `f` shifted by `j₁` (Mathlib's `sylvester`). -/
def sylGE (f g : ℕ → K) (m n : ℕ) : List (List K) :=
  (List.range (m + n)).map fun i => (List.range (m + n)).map fun j =>
    if j < m then (if j ≤ i ∧ i ≤ j + n then g (i - j) else 0)
    else (if j - m ≤ i ∧ i ≤ j - m + m then f (i - (j - m)) else 0)

/-- **P4-D2a.** The resultant by `detGE`. -/
def resGE (f g : ℕ → K) (m n : ℕ) : K := detGE (m + n) (sylGE f g m n)

/-! ### Correctness -/

omit [DecidableEq K] in
lemma headD_eq_getD (r : List K) : r.headD 0 = r.getD 0 0 := by
  cases r <;> rfl

omit [DecidableEq K] in
lemma getD_tail (r : List K) (j : ℕ) : r.tail.getD j 0 = r.getD (j + 1) 0 := by
  cases r <;> simp

omit [DecidableEq K] in
lemma getD_elimRow (p r : List K) (k j : ℕ) (hj : j < k) (hp : p.length = k + 1) (hr : r.length = k + 1) :
    (elimRow p r).getD j 0 = r.getD (j + 1) 0 - r.getD 0 0 / p.getD 0 0 * p.getD (j + 1) 0 := by
  unfold elimRow
  rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith, hp, hr]; omega), List.getElem_zipWith]
  simp only [headD_eq_getD]
  congr 1
  · rw [← List.getD_eq_getElem _ 0, getD_tail]
  · rw [← List.getD_eq_getElem _ 0, getD_tail]

omit [DecidableEq K] in
lemma length_elimRow (p r : List K) (k : ℕ) (hp : p.length = k + 1) (hr : r.length = k + 1) :
    (elimRow p r).length = k := by
  simp [elimRow, List.length_zipWith, hp, hr]

/-- **`detGE` is the determinant** on square list matrices, over any field. -/
theorem detGE_eq : ∀ (k : ℕ) (L : List (List K)), L.length = k → (∀ r ∈ L, r.length = k) →
    detGE k L = (toMatL k L).det
  | 0, L, _, _ => by rw [detGE, Matrix.det_fin_zero]
  | k + 1, L, hlen, hrow => by
    rcases h : L.findIdx? (fun r => r.headD 0 != 0) with _ | i
    · -- no pivot: column `0` is zero
      simp only [detGE, h]
      rw [Matrix.det_succ_column_zero]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hj : (j : ℕ) < L.length := by omega
      have h0 := List.findIdx?_eq_none_iff.1 h (L[(j : ℕ)]) (List.getElem_mem hj)
      have : lmat L j 0 = 0 := by
        rw [lmat, List.getD_eq_getElem _ _ hj, ← headD_eq_getD]
        simpa using h0
      simp [toMatL, this]
    · simp only [detGE, h]
      obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
      have hik : i < k + 1 := by omega
      set p := L[i] with hpdef
      have hpL : L.getD i [] = p := by rw [List.getD_eq_getElem _ _ hi]
      have hp0 : p.headD 0 ≠ 0 := by simpa using hp
      have hplen : p.length = k + 1 := hrow p (List.getElem_mem hi)
      rw [hpL]
      set B := toMatL (k + 1) L with hB
      let I : Fin (k + 1) := ⟨i, hik⟩
      let c : Fin (k + 1) → K := fun r => if r = I then 0 else lmat L r 0 / p.headD 0
      let A' : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r j => B r j - c r * B I j
      have hdet : A'.det = B.det :=
        Matrix.det_eq_of_forall_row_eq_smul_add_const (fun r => -c r) I (by simp [c])
          (fun r j => by simp only [A', Matrix.of_apply]; ring)
      have hBI : ∀ j : ℕ, lmat L i j = p.getD j 0 := fun j => by rw [lmat, hpL]
      have hA'0 : ∀ r : Fin (k + 1), r ≠ I → A' r 0 = 0 := fun r hr => by
        simp only [A', c, Matrix.of_apply, hB, toMatL, ite_eq_right hr, Fin.val_zero]
        rw [hBI, ← headD_eq_getD]
        field_simp
        ring
      rw [← hdet, Matrix.det_succ_column_zero, Finset.sum_eq_single I
        (fun b _ hb => by rw [hA'0 b hb]; ring) (fun h => absurd (Finset.mem_univ I) h)]
      have hAI : A' I 0 = p.headD 0 := by
        simp only [A', c, Matrix.of_apply, hB, toMatL, Fin.val_zero]
        rw [hBI, headD_eq_getD]
        simp
      rw [hAI]
      have hred_len : ((L.eraseIdx i).map (elimRow p)).length = k := by
        rw [List.length_map, List.length_eraseIdx, ite_eq_left hi]; omega
      have hred_row : ∀ r ∈ (L.eraseIdx i).map (elimRow p), r.length = k := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        exact length_elimRow p r' k hplen (hrow r' (List.mem_of_mem_eraseIdx hr'))
      rw [detGE_eq k _ hred_len hred_row]
      congr 2
      ext r j
      -- the minor of `A'` at `(I, 0)` is the reduced list matrix
      have hr : (r : ℕ) < (L.eraseIdx i).length := by
        rw [List.length_eraseIdx, ite_eq_left hi]; omega
      have hsa : ((I.succAbove r : Fin (k + 1)) : ℕ) = if (r : ℕ) < i then (r : ℕ) else (r : ℕ) + 1 := by
        by_cases hri : (r : ℕ) < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, I, hri]), ite_eq_left hri]; rfl
        · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, I]; omega), ite_eq_right hri]; rfl
      have hne : I.succAbove r ≠ I := Fin.succAbove_ne I r
      have hrow' : L[(I.succAbove r : ℕ)].length = k + 1 := hrow _ (List.getElem_mem _)
      have hel : (L.eraseIdx i)[(r : ℕ)] = L[(I.succAbove r : ℕ)] := by
        rw [List.getElem_eraseIdx]
        split_ifs with h' <;> simp only [hsa, h', ite_true, ite_false]
      simp only [toMatL, Matrix.of_apply, Matrix.submatrix_apply, A', c, ite_eq_right hne, hB, lmat]
      rw [List.getD_eq_getElem ((L.eraseIdx i).map (elimRow p)) [] (by rw [List.length_map]; exact hr),
        List.getElem_map, hel,
        getD_elimRow p _ k j j.2 hplen hrow', List.getD_eq_getElem L [] (by omega : (I.succAbove r : ℕ) < L.length),
        hpL, ← headD_eq_getD p, Fin.val_succ]

omit [DecidableEq K] in
lemma length_sylGE (f g : ℕ → K) (m n : ℕ) : (sylGE f g m n).length = m + n := by simp [sylGE]

omit [DecidableEq K] in
lemma row_sylGE (f g : ℕ → K) (m n : ℕ) : ∀ r ∈ sylGE f g m n, r.length = m + n := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
  simp

omit [DecidableEq K] in
lemma toMatL_sylGE (p q : K[X]) (m n : ℕ) :
    toMatL (m + n) (sylGE p.coeff q.coeff m n) = sylvester p q m n := by
  ext i j
  have hi : (i : ℕ) < m + n := i.2
  have hj : (j : ℕ) < m + n := j.2
  rw [toMatL, Matrix.of_apply, sylvester, Matrix.of_apply, lmat, sylGE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · rw [Fin.addCases_left]
    simp only [Fin.val_castAdd, j₁.2, ↓reduceIte, Set.mem_Icc]
  · rw [Fin.addCases_right]
    simp only [Fin.val_natAdd, show ¬ (m + (j₁ : ℕ) < m) by omega, ↓reduceIte, Set.mem_Icc,
      Nat.add_sub_cancel_left]

/-- **`resGE` is Mathlib's resultant**, over any field. -/
theorem resGE_eq (p q : K[X]) (m n : ℕ) : resGE p.coeff q.coeff m n = p.resultant q m n := by
  rw [resGE, detGE_eq _ _ (length_sylGE _ _ m n) (row_sylGE _ _ m n), toMatL_sylGE, resultant]

end Risch.GC
