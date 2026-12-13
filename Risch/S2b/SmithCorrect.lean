import Risch.S2b.RadDyn

/-!
# ADR 0064 (S1): `smith` is correct

For an integer matrix `M` (`D × B`), `smith M D B = (S, U, W)` satisfies:
- `smith_inv`: `W·U = 1` and `U·M = S·X` for an integer `X` (the elimination's invariant, kept by
  each swap, row and column operation as elementary matrix products);
- `smith_diag`: `S` is diagonal. A pivot step clears its row and column (`pivot_cleared`): an unfinished
  round leaves a Euclidean remainder smaller than the pivot, so the step's rounds are bounded by its
  first pivot, at most `Σ|A|`, the step's fuel (ADR 0064 §16.12, signed off 2026-12-12).

These are what `gensOf`'s success needs (ADR 0064 §16.12).
-/

namespace Risch.S2b.RadDyn

/-! ## (S1) Smith form: entry semantics of the list-matrix operations -/

/-- `A` has `r` rows, each of length `c`. -/
def Mat.Shape (A : Mat) (r c : ℕ) : Prop := A.length = r ∧ ∀ row ∈ A, row.length = c

theorem Mat.at_eq {A : Mat} {i j : ℕ} : A.at i j = (A.getD i []).getD j 0 := rfl

theorem at_swapRows (A : Mat) {i j : ℕ} (hi : i < A.length) (hj : j < A.length) (a c : ℕ) :
    (swapRows A i j).at a c = A.at (if a = j then i else if a = i then j else a) c := by
  unfold swapRows swapL Mat.at
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases haj : a = j
  · subst haj; simp [hj, List.getElem?_eq_getElem hi]
  · by_cases hai : a = i
    · subst hai; simp [hi, Ne.symm haj, haj, List.getElem?_eq_getElem hj]
    · simp [Ne.symm haj, Ne.symm hai, haj, hai]

theorem at_swapCols (A : Mat) {c : ℕ} (hA : ∀ row ∈ A, row.length = c) {i j : ℕ} (hi : i < c)
    (hj : j < c) (a b : ℕ) :
    (swapCols A i j).at a b = A.at a (if b = j then i else if b = i then j else b) := by
  unfold swapCols Mat.at
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[a]? with
  | none => simp
  | some row =>
    have hl : row.length = c := hA row (List.mem_of_getElem? h)
    simp only [Option.map_some, Option.getD_some]
    unfold swapL
    rw [List.getElem?_eq_getElem (by omega : i < row.length),
      List.getElem?_eq_getElem (by omega : j < row.length)]
    simp only [List.getElem?_set, List.length_set]
    by_cases hbj : b = j
    · subst hbj; simp [hl, hj, List.getElem?_eq_getElem (show i < row.length by omega)]
    · by_cases hbi : b = i
      · subst hbi; simp [hl, hi, Ne.symm hbj, hbj, List.getElem?_eq_getElem (show j < row.length by omega)]
      · simp [Ne.symm hbj, Ne.symm hbi, hbj, hbi]

theorem at_rowSub (A : Mat) {c : ℕ} (hA : ∀ row ∈ A, row.length = c) {i t : ℕ} (hi : i < A.length)
    (q : ℤ) (a b : ℕ) (hb : b < c) :
    (rowSub A i t q).at a b = if a = i then A.at i b - q * A.at t b else A.at a b := by
  unfold rowSub
  have hl : (A.getD i []).length = c := by
    rw [List.getD_eq_getElem _ _ hi]; exact hA _ (List.getElem_mem hi)
  conv_lhs => unfold Mat.at
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hai : a = i
  · subst hai
    have hl' : (A[a]?.getD []).length = c := by rw [← List.getD_eq_getElem?_getD]; exact hl
    simp only [hi, ite_true, Option.getD_some, List.getElem?_map, hl', List.getElem?_range hb,
      Option.map_some]
    rfl
  · simp only [Ne.symm hai, if_false, hai]
    rfl

theorem at_colSub (A : Mat) {c : ℕ} (hA : ∀ row ∈ A, row.length = c) {j t : ℕ} (hj : j < c) (q : ℤ)
    (a b : ℕ) (ha : a < A.length) :
    (colSub A j t q).at a b = if b = j then A.at a j - q * A.at a t else A.at a b := by
  unfold colSub Mat.at
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha,
    Option.map_some, Option.getD_some, List.getElem?_set]
  have hl : A[a].length = c := hA _ (List.getElem_mem ha)
  by_cases hbj : b = j
  · subst hbj; simp [hl, hj]
  · simp [Ne.symm hbj, hbj]

/-! ## The operations as matrix products -/

open Matrix

/-- `A`'s top-left `r × c` block as a matrix. -/
def toM (A : Mat) (r c : ℕ) : Matrix (Fin r) (Fin c) ℤ := fun i j => A.at i j

theorem toM_rowSub (A : Mat) {r c : ℕ} (hr : A.length = r) (hA : ∀ row ∈ A, row.length = c)
    (i t : Fin r) (hit : i ≠ t) (q : ℤ) :
    toM (rowSub A i t q) r c = transvection i t (-q) * toM A r c := by
  ext a b
  simp only [toM]
  rw [at_rowSub A hA (by omega) q a b b.isLt]
  by_cases hai : a = i
  · subst hai; rw [if_pos rfl, transvection_mul_apply_same]; simp [toM]; ring
  · rw [if_neg (fun h => hai (Fin.ext h)), transvection_mul_apply_of_ne _ _ _ _ hai]; rfl

theorem toM_colSub (A : Mat) {r c : ℕ} (hr : A.length = r) (hA : ∀ row ∈ A, row.length = c)
    (j t : Fin c) (hjt : j ≠ t) (q : ℤ) :
    toM (colSub A j t q) r c = toM A r c * transvection t j (-q) := by
  ext a b
  simp only [toM]
  rw [at_colSub A hA j.isLt q a b (by omega)]
  by_cases hbj : b = j
  · subst hbj; rw [if_pos rfl, mul_transvection_apply_same]; simp [toM]; ring
  · rw [if_neg (fun h => hbj (Fin.ext h)), mul_transvection_apply_of_ne _ _ _ _ hbj]; rfl

theorem toM_swapRows (A : Mat) {r c : ℕ} (hr : A.length = r) (i j : Fin r) :
    toM (swapRows A i j) r c = (toM A r c).submatrix (Equiv.swap i j) id := by
  ext a b
  simp only [toM, submatrix_apply, id]
  rw [at_swapRows A (by omega) (by omega)]
  congr 1
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem toM_swapCols (A : Mat) {r c : ℕ} (hA : ∀ row ∈ A, row.length = c) (i j : Fin c) :
    toM (swapCols A i j) r c = (toM A r c).submatrix id (Equiv.swap i j) := by
  ext a b
  simp only [toM, submatrix_apply, id]
  rw [at_swapCols A hA i.isLt j.isLt]
  congr 1
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

/-! ## Shapes -/

theorem length_swapL {α : Type} (l : List α) (i j : ℕ) : (swapL l i j).length = l.length := by
  unfold swapL; split <;> simp

theorem mem_swapL {α : Type} {l : List α} {i j : ℕ} {x : α} (h : x ∈ swapL l i j) : x ∈ l := by
  unfold swapL at h
  split at h
  · rename_i a b ha hb
    rcases List.mem_or_eq_of_mem_set h with h | rfl
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact h
      · exact List.mem_of_getElem? hb
    · exact List.mem_of_getElem? ha
  · exact h

theorem shape_swapRows {A : Mat} {c : ℕ} (hA : ∀ row ∈ A, row.length = c) (i j : ℕ) :
    (swapRows A i j).length = A.length ∧ ∀ row ∈ swapRows A i j, row.length = c :=
  ⟨length_swapL _ _ _, fun row h => hA row (mem_swapL h)⟩

theorem shape_swapCols {A : Mat} {c : ℕ} (hA : ∀ row ∈ A, row.length = c) (i j : ℕ) :
    (swapCols A i j).length = A.length ∧ ∀ row ∈ swapCols A i j, row.length = c := by
  refine ⟨by simp [swapCols], fun row h => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [length_swapL]; exact hA r hr

theorem shape_rowSub {A : Mat} {c : ℕ} (hA : ∀ row ∈ A, row.length = c) {i : ℕ} (hi : i < A.length)
    (t : ℕ) (q : ℤ) :
    (rowSub A i t q).length = A.length ∧ ∀ row ∈ rowSub A i t q, row.length = c := by
  refine ⟨by simp [rowSub], fun row h => ?_⟩
  unfold rowSub at h
  rcases List.mem_or_eq_of_mem_set h with h | rfl
  · exact hA row h
  · simp only [List.length_map, List.length_range]
    rw [List.getD_eq_getElem _ _ hi]; exact hA _ (List.getElem_mem hi)

theorem shape_colSub {A : Mat} {c : ℕ} (hA : ∀ row ∈ A, row.length = c) (j t : ℕ) (q : ℤ) :
    (colSub A j t q).length = A.length ∧ ∀ row ∈ colSub A j t q, row.length = c := by
  refine ⟨by simp [colSub], fun row h => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [List.length_set]; exact hA r hr

/-! ## The invariant -/

/-- The elimination's invariant for `M` (`D × B`): `A` is `D × B`, `U` and `W` are `D × D`,
`W·U = 1`, and `U·M = A·X` for some integer `X`. -/
structure SInv (M : Mat) (D B : ℕ) (s : Mat × Mat × Mat) : Prop where
  lA : s.1.length = D
  rA : ∀ row ∈ s.1, row.length = B
  lU : s.2.1.length = D
  rU : ∀ row ∈ s.2.1, row.length = D
  lW : s.2.2.length = D
  rW : ∀ row ∈ s.2.2, row.length = D
  wu : toM s.2.2 D D * toM s.2.1 D D = 1
  ux : ∃ X : Matrix (Fin B) (Fin B) ℤ, toM s.2.1 D D * toM M D B = toM s.1 D B * X

theorem SInv.swap {M : Mat} {D B : ℕ} {A U W : Mat} (h : SInv M D B (A, U, W)) (t i : Fin D)
    (t' j : Fin B) :
    SInv M D B (swapCols (swapRows A t i) t' j, swapRows U t i, swapCols W t i) := by
  obtain ⟨lA, rA, lU, rU, lW, rW, wu, X, hX⟩ := h
  dsimp only at lA rA lU rU lW rW wu hX
  have sA := shape_swapRows rA t i
  have sA' := shape_swapCols sA.2 t' j
  have sU := shape_swapRows rU t i
  have sW := shape_swapCols rW t i
  refine ⟨by rw [sA'.1, sA.1, lA], sA'.2, by rw [sU.1, lU], sU.2, by rw [sW.1, lW], sW.2, ?_, ?_⟩
  · simp only
    rw [toM_swapCols W rW, toM_swapRows U (by simpa using lU)]
    rw [show (toM W D D).submatrix id (Equiv.swap t i) * (toM U D D).submatrix (Equiv.swap t i) id =
        toM W D D * toM U D D from by
      ext a b
      simp only [mul_apply, submatrix_apply, id]
      exact Fintype.sum_equiv (Equiv.swap t i) _ _ (fun x => by simp)]
    exact wu
  · refine ⟨X.submatrix (Equiv.swap t' j) id, ?_⟩
    simp only
    rw [toM_swapCols _ sA.2, toM_swapRows A (by simpa using lA), toM_swapRows U (by simpa using lU)]
    ext a b
    have := congrFun (congrFun hX (Equiv.swap t i a)) b
    simp only [mul_apply, submatrix_apply, id] at this ⊢
    rw [this]
    exact Fintype.sum_equiv (Equiv.swap t' j) _ _ (fun x => by simp)

theorem SInv.row {M : Mat} {D B : ℕ} {A U W : Mat} (h : SInv M D B (A, U, W)) (i t : Fin D)
    (hit : i ≠ t) (q : ℤ) :
    SInv M D B (rowSub A i t q, rowSub U i t q, colSub W t i (-q)) := by
  obtain ⟨lA, rA, lU, rU, lW, rW, wu, X, hX⟩ := h
  dsimp only at lA rA lU rU lW rW wu hX
  have sA := shape_rowSub rA (show (i : ℕ) < A.length by omega) t q
  have sU := shape_rowSub rU (show (i : ℕ) < U.length by omega) t q
  have sW := shape_colSub rW t i (-q)
  refine ⟨by rw [sA.1, lA], sA.2, by rw [sU.1, lU], sU.2, by rw [sW.1, lW], sW.2, ?_, ⟨X, ?_⟩⟩
  · simp only
    rw [toM_colSub W lW rW t i (Ne.symm hit), toM_rowSub U lU rU i t hit, neg_neg,
      Matrix.mul_assoc, ← Matrix.mul_assoc (transvection i t q), transvection_mul_transvection_same _ _ hit,
      add_neg_cancel, transvection_zero, Matrix.one_mul, wu]
  · simp only
    rw [toM_rowSub U lU rU i t hit, toM_rowSub A lA rA i t hit, Matrix.mul_assoc, hX, Matrix.mul_assoc]

theorem SInv.col {M : Mat} {D B : ℕ} {A U W : Mat} (h : SInv M D B (A, U, W)) (j t : Fin B)
    (hjt : j ≠ t) (q : ℤ) : SInv M D B (colSub A j t q, U, W) := by
  obtain ⟨lA, rA, lU, rU, lW, rW, wu, X, hX⟩ := h
  dsimp only at lA rA lU rU lW rW wu hX
  have sA := shape_colSub rA j t q
  refine ⟨by rw [sA.1, lA], sA.2, lU, rU, lW, rW, wu, ⟨transvection t j q * X, ?_⟩⟩
  simp only
  rw [toM_colSub A lA rA j t hjt, Matrix.mul_assoc, ← Matrix.mul_assoc (transvection t j (-q)),
    transvection_mul_transvection_same _ _ (Ne.symm hjt), neg_add_cancel, transvection_zero,
    Matrix.one_mul, hX]

/-! ## `minEntry` -/

/-- What `minEntry` returns: a nonzero entry of least absolute value in rows `≥ t`, columns `≥ t`. -/
def MinSpec (A : Mat) (D B t : ℕ) (ij : ℕ × ℕ) : Prop :=
  ij.1 < D ∧ ij.2 < B ∧ t ≤ ij.1 ∧ t ≤ ij.2 ∧ A.at ij.1 ij.2 ≠ 0 ∧
    ∀ a b, a < D → b < B → t ≤ a → t ≤ b → A.at a b ≠ 0 → (A.at ij.1 ij.2).natAbs ≤ (A.at a b).natAbs

/-- `minEntry`'s step. -/
def minStep (A : Mat) (t : ℕ) (best : Option (ℕ × ℕ)) (ij : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if ij.1 < t || ij.2 < t || A.at ij.1 ij.2 == 0 then best else
  match best with
  | none => some ij
  | some b => if (A.at ij.1 ij.2).natAbs < (A.at b.1 b.2).natAbs then some ij else best

theorem minEntry_eq (A : Mat) (D B t : ℕ) :
    minEntry A D B t = ((List.range D).flatMap fun i => (List.range B).map fun j => (i, j)).foldl
      (minStep A t) none := rfl

/-- Good candidates: in range, in the lower-right block, nonzero. -/
def GoodE (A : Mat) (D B t : ℕ) (b : ℕ × ℕ) : Prop :=
  b.1 < D ∧ b.2 < B ∧ t ≤ b.1 ∧ t ≤ b.2 ∧ A.at b.1 b.2 ≠ 0

theorem minStep_good {A : Mat} {D B t : ℕ} {best : Option (ℕ × ℕ)} {ij : ℕ × ℕ}
    (hij : ij.1 < D ∧ ij.2 < B) (hb : ∀ b ∈ best, GoodE A D B t b) :
    ∀ b ∈ minStep A t best ij, GoodE A D B t b ∧
      (∀ b0 ∈ best, (A.at b.1 b.2).natAbs ≤ (A.at b0.1 b0.2).natAbs) ∧
      (t ≤ ij.1 → t ≤ ij.2 → A.at ij.1 ij.2 ≠ 0 → (A.at b.1 b.2).natAbs ≤ (A.at ij.1 ij.2).natAbs) := by
  intro b hbm
  unfold minStep at hbm
  split_ifs at hbm with hskip
  · refine ⟨hb b hbm, fun b0 hb0 => ?_, fun h1 h2 h3 => ?_⟩
    · simp only [Option.mem_def] at hbm hb0; rw [hbm] at hb0; cases hb0; exact le_rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hskip
    obtain ⟨⟨ht1, ht2⟩, hnz⟩ := hskip
    have hg : GoodE A D B t ij := ⟨hij.1, hij.2, by omega, by omega, hnz⟩
    cases best with
    | none =>
      simp only [Option.mem_def, Option.some.injEq] at hbm; subst hbm
      exact ⟨hg, ⟨fun b0 h => by simp at h, fun _ _ _ => le_rfl⟩⟩
    | some c =>
      simp only at hbm
      split_ifs at hbm with hlt
      · simp only [Option.mem_def, Option.some.injEq] at hbm; subst hbm
        refine ⟨hg, fun b0 h => ?_, fun _ _ _ => le_rfl⟩
        simp only [Option.mem_def, Option.some.injEq] at h; subst h; omega
      · simp only [Option.mem_def, Option.some.injEq] at hbm; subst hbm
        refine ⟨hb c rfl, fun b0 h => ?_, fun _ _ _ => by omega⟩
        simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact le_rfl

theorem minStep_none {A : Mat} {t : ℕ} {best : Option (ℕ × ℕ)} {ij : ℕ × ℕ}
    (h : minStep A t best ij = none) : best = none ∧ (t ≤ ij.1 → t ≤ ij.2 → A.at ij.1 ij.2 = 0) := by
  unfold minStep at h
  split_ifs at h with hskip
  · refine ⟨h, fun h1 h2 => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip; omega
  · cases best with
    | none => cases h
    | some c => simp only at h; split_ifs at h

theorem minFold_spec (A : Mat) (D B t : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (best : Option (ℕ × ℕ)), (∀ ij ∈ l, ij.1 < D ∧ ij.2 < B) →
    (∀ b ∈ best, GoodE A D B t b) →
    (∀ b ∈ l.foldl (minStep A t) best, GoodE A D B t b ∧
      (∀ b0 ∈ best, (A.at b.1 b.2).natAbs ≤ (A.at b0.1 b0.2).natAbs) ∧
      ∀ ij ∈ l, t ≤ ij.1 → t ≤ ij.2 → A.at ij.1 ij.2 ≠ 0 → (A.at b.1 b.2).natAbs ≤ (A.at ij.1 ij.2).natAbs) ∧
    (l.foldl (minStep A t) best = none → best = none ∧
      ∀ ij ∈ l, t ≤ ij.1 → t ≤ ij.2 → A.at ij.1 ij.2 = 0)
  | [], best, _, hb => by
    refine ⟨fun b hb' => ⟨hb b hb', fun b0 hb0 => ?_, by simp⟩, fun h => ⟨h, by simp⟩⟩
    simp only [List.foldl_nil, Option.mem_def] at hb' hb0; rw [hb'] at hb0; cases hb0; exact le_rfl
  | ij :: l, best, hl, hb => by
    simp only [List.foldl_cons]
    have hl' : ∀ x ∈ l, x.1 < D ∧ x.2 < B := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hst := minStep_good (hl ij List.mem_cons_self) hb
    obtain ⟨ih1, ih2⟩ := minFold_spec A D B t l (minStep A t best ij) hl' (fun b h => (hst b h).1)
    refine ⟨fun b hbr => ?_, fun h => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := ih1 b hbr
      refine ⟨a1, fun b0 hb0 => ?_, fun x hx h1 h2 h3 => ?_⟩
      · cases hm : minStep A t best ij with
        | none => rw [(minStep_none hm).1] at hb0; simp at hb0
        | some c => exact le_trans (a2 c hm) ((hst c hm).2.1 b0 hb0)
      · rcases List.mem_cons.mp hx with rfl | hx
        · cases hm : minStep A t best x with
          | none => exact absurd ((minStep_none hm).2 h1 h2) h3
          | some c => exact le_trans (a2 c hm) ((hst c hm).2.2 h1 h2 h3)
        · exact a3 x hx h1 h2 h3
    · obtain ⟨h1, h2⟩ := ih2 h
      obtain ⟨h3, h4⟩ := minStep_none h1
      exact ⟨h3, fun x hx hx1 hx2 => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h4 hx1 hx2
        · exact h2 x hx hx1 hx2⟩

theorem mem_pairs {D B : ℕ} {ij : ℕ × ℕ} :
    ij ∈ ((List.range D).flatMap fun i => (List.range B).map fun j => (i, j)) ↔ ij.1 < D ∧ ij.2 < B := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, hj⟩
  · intro h; exact ⟨ij.1, h.1, ij.2, h.2, rfl⟩

theorem minEntry_some {A : Mat} {D B t : ℕ} {ij : ℕ × ℕ} (h : minEntry A D B t = some ij) :
    GoodE A D B t ij ∧ ∀ a b, a < D → b < B → t ≤ a → t ≤ b → A.at a b ≠ 0 →
      (A.at ij.1 ij.2).natAbs ≤ (A.at a b).natAbs := by
  rw [minEntry_eq] at h
  obtain ⟨h1, -⟩ := minFold_spec A D B t _ none (fun x hx => mem_pairs.mp hx) (by simp)
  obtain ⟨g, -, hmin⟩ := h1 ij h
  exact ⟨g, fun a b ha hb h1 h2 h3 => hmin (a, b) (mem_pairs.mpr ⟨ha, hb⟩) h1 h2 h3⟩

theorem minEntry_none {A : Mat} {D B t : ℕ} (h : minEntry A D B t = none) :
    ∀ a b, a < D → b < B → t ≤ a → t ≤ b → A.at a b = 0 := by
  rw [minEntry_eq] at h
  obtain ⟨-, h2⟩ := minFold_spec A D B t _ none (fun x hx => mem_pairs.mp hx) (by simp)
  exact fun a b ha hb h1 h2' => (h2 h).2 (a, b) (mem_pairs.mpr ⟨ha, hb⟩) h1 h2'

/-! ## `pivot` and `smith` keep the invariant -/

theorem rowFold_inv {M : Mat} {D B : ℕ} (t : ℕ) (ht : t < D) (p : ℤ) :
    ∀ (l : List ℕ) (s : Mat × Mat × Mat), (∀ i ∈ l, i < D) → SInv M D B s →
    SInv M D B (l.foldl (fun (s : Mat × Mat × Mat) i =>
      if i ≤ t then s else
      let q := s.1.at i t / p
      (rowSub s.1 i t q, rowSub s.2.1 i t q, colSub s.2.2 t i (-q))) s)
  | [], s, _, h => h
  | i :: l, s, hl, h => by
    simp only [List.foldl_cons]
    refine rowFold_inv t ht p l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    split_ifs with hit
    · exact h
    · obtain ⟨A, U, W⟩ := s
      exact SInv.row h ⟨i, hl i List.mem_cons_self⟩ ⟨t, ht⟩ (fun he => hit (by
        have := congrArg Fin.val he; simp at this; omega)) _

theorem colFold_inv {M : Mat} {D B : ℕ} (t : ℕ) (ht : t < B) (p : ℤ) (U W : Mat) :
    ∀ (l : List ℕ) (A : Mat), (∀ j ∈ l, j < B) → SInv M D B (A, U, W) →
    SInv M D B (l.foldl (fun A j => if j ≤ t then A else colSub A j t (A.at t j / p)) A, U, W)
  | [], A, _, h => h
  | j :: l, A, hl, h => by
    simp only [List.foldl_cons]
    refine colFold_inv t ht p U W l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    split_ifs with hjt
    · exact h
    · exact SInv.col h ⟨j, hl j List.mem_cons_self⟩ ⟨t, ht⟩ (fun he => hjt (by
        have := congrArg Fin.val he; simp at this; omega)) _

theorem pivot_inv {M : Mat} {D B t : ℕ} (htD : t < D) (htB : t < B) :
    ∀ (fuel : ℕ) (s : Mat × Mat × Mat), SInv M D B s → SInv M D B (pivot D B t fuel s)
  | 0, s, h => h
  | fuel + 1, (A, U, W), h => by
    unfold pivot
    split
    · exact h
    · rename_i i j hm
      obtain ⟨⟨hi, hj, -⟩, -⟩ := minEntry_some hm
      have h1 := SInv.swap h ⟨t, htD⟩ ⟨i, hi⟩ ⟨t, htB⟩ ⟨j, hj⟩
      have h2 := rowFold_inv (M := M) (B := B) t htD
        ((swapCols (swapRows A t i) t j).at t t) (List.range D) _
        (fun x hx => List.mem_range.mp hx) h1
      dsimp only
      split_ifs
      · exact colFold_inv (M := M) (D := D) t htB _ _ _ (List.range B) _
          (fun x hx => List.mem_range.mp hx) h2
      · exact pivot_inv htD htB fuel _ (colFold_inv (M := M) (D := D) t htB _ _ _ (List.range B) _
          (fun x hx => List.mem_range.mp hx) h2)

theorem init_inv (M : Mat) (D B : ℕ) (hM : M.length = D) (hMr : ∀ row ∈ M, row.length = B) :
    SInv M D B (M, eye D, eye D) := by
  have hel : (eye D).length = D := by simp [eye]
  have her : ∀ row ∈ eye D, row.length = D := by
    intro row h; simp only [eye, List.mem_map, List.mem_range] at h
    obtain ⟨i, -, rfl⟩ := h; simp
  have he : toM (eye D) D D = 1 := by
    ext a b
    simp only [toM, Mat.at, eye, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range a.isLt, List.getElem?_range b.isLt, Option.map_some, Option.getD_some,
      one_apply, Fin.ext_iff]
  exact ⟨hM, hMr, hel, her, hel, her, by simp only [he, Matrix.one_mul], ⟨1, by simp only [he, Matrix.one_mul,
      Matrix.mul_one]⟩⟩

theorem smith_inv (M : Mat) (D B : ℕ) (hM : M.length = D) (hMr : ∀ row ∈ M, row.length = B) :
    SInv M D B (smith M D B) := by
  unfold smith
  have h0 := init_inv M D B hM hMr
  suffices ∀ (l : List ℕ) (s : Mat × Mat × Mat), (∀ t ∈ l, t < min D B) → SInv M D B s →
      SInv M D B (l.foldl (fun s t => pivot D B t (2 + (s.1.map fun r => (r.map Int.natAbs).sum).sum) s) s) from
    this _ _ (fun t ht => List.mem_range.mp ht) h0
  intro l
  induction l with
  | nil => intro s _ h; exact h
  | cons t l ih =>
    intro s hl h
    simp only [List.foldl_cons]
    have ht := hl t List.mem_cons_self
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (pivot_inv (by omega) (by omega) _ _ h)

/-! ## The row and column loops, entry by entry -/

/-- The row loop's effect on `A`: rows `t < a < D` reduced by row `t`, the rest unchanged. -/
theorem rowFold_at {D B t : ℕ} (htD : t < D) (htB : t < B) (p : ℤ) :
    ∀ (l : List ℕ) (s : Mat × Mat × Mat), l.Nodup → (∀ i ∈ l, i < D) → s.1.length = D →
    (∀ row ∈ s.1, row.length = B) → ∀ a b, b < B →
    (l.foldl (fun (s : Mat × Mat × Mat) i =>
      if i ≤ t then s else
      let q := s.1.at i t / p
      (rowSub s.1 i t q, rowSub s.2.1 i t q, colSub s.2.2 t i (-q))) s).1.at a b =
      if a ∈ l ∧ t < a then s.1.at a b - (s.1.at a t / p) * s.1.at t b else s.1.at a b
  | [], s, _, _, _, _, a, b, _ => by simp
  | i :: l, s, hnd, hl, hlen, hrow, a, b, hb => by
    simp only [List.foldl_cons]
    have hiD := hl i List.mem_cons_self
    have hnd' := (List.nodup_cons.mp hnd)
    have hl' : ∀ x ∈ l, x < D := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hit : i ≤ t
    · rw [if_pos hit, rowFold_at htD htB p l s hnd'.2 hl' hlen hrow a b hb]
      by_cases hai : a = i
      · subst hai
        rw [if_neg (fun h => hnd'.1 h.1), if_neg (by omega)]
      · simp only [List.mem_cons, hai, false_or]
    · rw [if_neg hit]
      have sh := shape_rowSub hrow (show i < s.1.length by omega) t (s.1.at i t / p)
      rw [rowFold_at htD htB p l _ hnd'.2 hl' (by rw [sh.1, hlen]) sh.2 a b hb]
      simp only
      have hri : ∀ c, c < B → ∀ x, x ≠ i → (rowSub s.1 i t (s.1.at i t / p)).at x c = s.1.at x c :=
        fun c hc x hx => by rw [at_rowSub s.1 hrow (by omega) _ x c hc, if_neg hx]
      by_cases hai : a = i
      · subst hai
        rw [if_neg (fun h => hnd'.1 h.1), if_pos ⟨List.mem_cons_self, by omega⟩,
          at_rowSub s.1 hrow (by omega) _ a b hb, if_pos rfl]
      · rw [hri b hb a hai]
        by_cases hal : a ∈ l ∧ t < a
        · rw [if_pos hal, if_pos ⟨List.mem_cons_of_mem _ hal.1, hal.2⟩, hri b hb t (by omega),
            hri t htB a hai]
        · rw [if_neg hal, if_neg (by simp only [List.mem_cons, hai, false_or]; exact hal)]

/-- The column loop's effect: columns `t < b < B` reduced by column `t`, the rest unchanged. -/
theorem colFold_at {D B t : ℕ} (htD : t < D) (htB : t < B) (p : ℤ) :
    ∀ (l : List ℕ) (A : Mat), l.Nodup → (∀ j ∈ l, j < B) → A.length = D →
    (∀ row ∈ A, row.length = B) → ∀ a b, a < D →
    (l.foldl (fun A j => if j ≤ t then A else colSub A j t (A.at t j / p)) A).at a b =
      if b ∈ l ∧ t < b then A.at a b - (A.at t b / p) * A.at a t else A.at a b
  | [], A, _, _, _, _, a, b, _ => by simp
  | j :: l, A, hnd, hl, hlen, hrow, a, b, ha => by
    simp only [List.foldl_cons]
    have hjB := hl j List.mem_cons_self
    have hnd' := (List.nodup_cons.mp hnd)
    have hl' : ∀ x ∈ l, x < B := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hjt : j ≤ t
    · rw [if_pos hjt, colFold_at htD htB p l A hnd'.2 hl' hlen hrow a b ha]
      by_cases hbj : b = j
      · subst hbj
        rw [if_neg (fun h => hnd'.1 h.1), if_neg (by omega)]
      · simp only [List.mem_cons, hbj, false_or]
    · rw [if_neg hjt]
      have sh := shape_colSub hrow j t (A.at t j / p)
      rw [colFold_at htD htB p l _ hnd'.2 hl' (by rw [sh.1, hlen]) sh.2 a b ha]
      have hcj : ∀ x, x < D → ∀ c, c ≠ j → (colSub A j t (A.at t j / p)).at x c = A.at x c :=
        fun x hx c hc => by rw [at_colSub A hrow hjB _ x c (by omega), if_neg hc]
      by_cases hbj : b = j
      · subst hbj
        rw [if_neg (fun h => hnd'.1 h.1), if_pos ⟨List.mem_cons_self, by omega⟩,
          at_colSub A hrow hjB _ a b (by omega), if_pos rfl]
      · rw [hcj a ha b hbj]
        by_cases hbl : b ∈ l ∧ t < b
        · rw [if_pos hbl, if_pos ⟨List.mem_cons_of_mem _ hbl.1, hbl.2⟩, hcj t (by omega) b hbj,
            hcj a ha t (by omega)]
        · rw [if_neg hbl, if_neg (by simp only [List.mem_cons, hbj, false_or]; exact hbl)]

/-! ## Clearing -/

/-- Rows and columns before `t` are zero off the diagonal. -/
def Cleared (A : Mat) (D B t : ℕ) : Prop :=
  ∀ a b, a < D → b < B → a ≠ b → (a < t ∨ b < t) → A.at a b = 0

theorem cleared_swap {A : Mat} {D B t i j : ℕ} (hA : Cleared A D B t) (hlen : A.length = D)
    (hrow : ∀ row ∈ A, row.length = B) (htD : t < D) (htB : t < B) (hti : t ≤ i) (hiD : i < D)
    (htj : t ≤ j) (hjB : j < B) : Cleared (swapCols (swapRows A t i) t j) D B t := by
  intro a b ha hb hab hlt
  have sR := shape_swapRows hrow t i
  rw [at_swapCols _ sR.2 htB hjB, at_swapRows A (by omega) (by omega)]
  apply hA
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem cleared_succ_of_zero {A : Mat} {D B t : ℕ} (hA : Cleared A D B t)
    (hrow : ∀ a, t < a → a < D → A.at a t = 0) (hcol : ∀ b, t < b → b < B → A.at t b = 0) :
    Cleared A D B (t + 1) := by
  intro a b ha hb hab hlt
  by_cases h : a < t ∨ b < t
  · exact hA a b ha hb hab h
  · have : a = t ∨ b = t := by omega
    rcases this with rfl | rfl
    · exact hcol b (by omega) hb
    · exact hrow a (by omega) ha

/-- One round of `pivot` at `t` after the swap to `(i, j)`: what the reduced matrix looks like. -/
theorem round_facts {M : Mat} {D B t i j : ℕ} {A U W : Mat} (h : SInv M D B (A, U, W))
    (hC : Cleared A D B t) (htD : t < D) (htB : t < B) (hti : t ≤ i) (hiD : i < D) (htj : t ≤ j)
    (hjB : j < B) :
    let A1 := swapCols (swapRows A t i) t j
    let p := A1.at t t
    let S2 := (List.range D).foldl (fun (s : Mat × Mat × Mat) i' =>
      if i' ≤ t then s else
      let q := s.1.at i' t / p
      (rowSub s.1 i' t q, rowSub s.2.1 i' t q, colSub s.2.2 t i' (-q)))
      (A1, swapRows U t i, swapCols W t i)
    let A3 := (List.range B).foldl (fun A j' => if j' ≤ t then A else colSub A j' t (A.at t j' / p)) S2.1
    p = A.at i j ∧ Cleared A3 D B t ∧ A3.at t t = p ∧
    (∀ a, t < a → a < D → A3.at a t = A1.at a t % p) ∧
    (∀ b, t < b → b < B → A3.at t b = A1.at t b % p) := by
  intro A1 p S2 A3
  have hS2 : SInv M D B S2 :=
    rowFold_inv t htD p (List.range D) _ (fun x hx => List.mem_range.mp hx)
      (SInv.swap h ⟨t, htD⟩ ⟨i, hiD⟩ ⟨t, htB⟩ ⟨j, hjB⟩)
  obtain ⟨lA, rA, lU, rU, lW, rW, -, -⟩ := h
  dsimp only at lA rA lU rU lW rW
  have sR := shape_swapRows rA t i
  have sA1 := shape_swapCols sR.2 t j
  have lA1 : A1.length = D := by rw [sA1.1, sR.1, lA]
  have hp : p = A.at i j := by
    show (swapCols (swapRows A t i) t j).at t t = _
    rw [at_swapCols _ sR.2 htB hjB, at_swapRows A (by omega) (by omega)]
    congr 1 <;> split_ifs <;> omega
  have hC1 : Cleared A1 D B t := cleared_swap hC lA rA htD htB hti hiD htj hjB
  -- the row loop
  have h2 : ∀ a b, b < B → S2.1.at a b =
      if a ∈ List.range D ∧ t < a then A1.at a b - (A1.at a t / p) * A1.at t b else A1.at a b :=
    fun a b hb => rowFold_at htD htB p (List.range D) (A1, swapRows U t i, swapCols W t i)
      (List.nodup_range) (fun x hx => List.mem_range.mp hx) lA1 sA1.2 a b hb
  have sh2 : S2.1.length = D ∧ ∀ row ∈ S2.1, row.length = B := ⟨hS2.lA, hS2.rA⟩
  have h3 : ∀ a b, a < D → A3.at a b =
      if b ∈ List.range B ∧ t < b then S2.1.at a b - (S2.1.at t b / p) * S2.1.at a t else S2.1.at a b :=
    fun a b ha => colFold_at htD htB p (List.range B) S2.1 List.nodup_range
      (fun x hx => List.mem_range.mp hx) sh2.1 sh2.2 a b ha
  have h2t : ∀ b, b < B → S2.1.at t b = A1.at t b := fun b hb => by
    rw [h2 t b hb, if_neg (by omega)]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb hab hlt
    rw [h3 a b ha]
    have z1 : ∀ c, c < B → a ≠ c → (a < t ∨ c < t) → S2.1.at a c = 0 := by
      intro c hc hac hl
      rw [h2 a c hc]
      split_ifs with hat
      · rw [hC1 a c ha hc hac hl, hC1 t c htD hc (by omega) (by omega), mul_zero, sub_zero]
      · exact hC1 a c ha hc hac hl
    split_ifs with hbt
    · rcases hlt with hl | hl
      · rw [z1 b hb hab (.inl hl), z1 t htB (by omega) (.inl hl), mul_zero, sub_zero]
      · omega
    · exact z1 b hb hab hlt
  · rw [h3 t t htD, if_neg (by omega), h2t t htB]
  · intro a hta haD
    rw [h3 a t haD, if_neg (by omega), h2 a t htB, if_pos ⟨List.mem_range.mpr haD, hta⟩,
      Int.emod_def]
    ring
  · intro b htb hbB
    rw [h3 t b htD, if_pos ⟨List.mem_range.mpr hbB, htb⟩, h2t b hbB, h2t t htB, Int.emod_def]
    ring

theorem natAbs_emod_lt' (a p : ℤ) (hp : p ≠ 0) : (a % p).natAbs < p.natAbs := by
  have h1 := Int.emod_nonneg a hp
  have h2 := Int.emod_lt a hp
  omega

/-- A zero lower-right block after a `none` from `minEntry` clears step `t`. -/
theorem cleared_of_none {A : Mat} {D B t : ℕ} (htD : t < D) (htB : t < B) (hC : Cleared A D B t)
    (hm : minEntry A D B t = none) : Cleared A D B (t + 1) :=
  cleared_succ_of_zero hC (fun a hta haD => minEntry_none hm a t haD htB (by omega) le_rfl)
    (fun b htb hbB => minEntry_none hm t b htD hbB le_rfl (by omega))

/-- **`pivot` clears step `t`** when its fuel exceeds the least nonzero entry of the block. -/
theorem pivot_cleared {M : Mat} {D B t : ℕ} (htD : t < D) (htB : t < B) :
    ∀ (fuel : ℕ) (s : Mat × Mat × Mat), SInv M D B s → Cleared s.1 D B t →
    (∀ ij, minEntry s.1 D B t = some ij → (s.1.at ij.1 ij.2).natAbs < fuel) →
    Cleared (pivot D B t fuel s).1 D B (t + 1)
  | 0, s, _, hC, hf => by
    cases hm : minEntry s.1 D B t with
    | none => exact cleared_of_none htD htB hC hm
    | some ij => exact absurd (hf ij hm) (Nat.not_lt_zero _)
  | fuel + 1, (A, U, W), h, hC, hf => by
    unfold pivot
    split
    · exact cleared_of_none htD htB hC ‹_›
    · rename_i i j hm
      obtain ⟨⟨hiD, hjB, hti, htj, hnz⟩, -⟩ := minEntry_some hm
      dsimp only at hiD hjB hti htj hnz
      obtain ⟨hp, hC3, hpp, hcol, hrow⟩ := round_facts h hC htD htB hti hiD htj hjB
      have hfp := hf (i, j) hm
      have hp0 : (swapCols (swapRows A t i) t j).at t t ≠ 0 := by rw [hp]; exact hnz
      dsimp only
      split_ifs with hex
      · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hex
        exact cleared_succ_of_zero hC3 (fun a hta haD => (hex.1 a haD).resolve_left (by omega))
          (fun b htb hbB => (hex.2 b hbB).resolve_left (by omega))
      · refine pivot_cleared (M := M) htD htB fuel _ ?_ hC3 ?_
        · exact colFold_inv (M := M) (D := D) t htB _ _ _ (List.range B) _
            (fun x hx => List.mem_range.mp hx) (rowFold_inv (M := M) (B := B) t htD _ (List.range D) _
              (fun x hx => List.mem_range.mp hx) (SInv.swap h ⟨t, htD⟩ ⟨i, hiD⟩ ⟨t, htB⟩ ⟨j, hjB⟩))
        · intro ij' hm'
          obtain ⟨-, hmin⟩ := minEntry_some hm'
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq, not_and_or, not_forall, not_or] at hex
          rcases hex with ⟨a, haD, hta, ha0⟩ | ⟨b, hbB, htb, hb0⟩
          · have e1 := hmin a t haD htB (by omega) le_rfl ha0
            rw [hcol a (by omega) haD] at e1
            have e2 := natAbs_emod_lt' ((swapCols (swapRows A t i) t j).at a t) _ hp0
            change (A.at i j).natAbs < fuel + 1 at hfp
            rw [← hp] at hfp
            omega
          · have e1 := hmin t b htD hbB le_rfl (by omega) hb0
            rw [hrow b (by omega) hbB] at e1
            have e2 := natAbs_emod_lt' ((swapCols (swapRows A t i) t j).at t b) _ hp0
            change (A.at i j).natAbs < fuel + 1 at hfp
            rw [← hp] at hfp
            omega

/-- Every entry is at most the sum of all absolute values. -/
theorem natAbs_at_le_sum (A : Mat) (a b : ℕ) :
    (A.at a b).natAbs ≤ (A.map fun r => (r.map Int.natAbs).sum).sum := by
  unfold Mat.at
  simp only [List.getD_eq_getElem?_getD]
  cases ha : A[a]? with
  | none => simp
  | some row =>
    have hrow : row ∈ A := List.mem_of_getElem? ha
    simp only [Option.getD_some]
    have h1 : (row[b]?.getD 0).natAbs ≤ (row.map Int.natAbs).sum := by
      cases hb : row[b]? with
      | none => simp
      | some x =>
        simp only [Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, List.mem_of_getElem? hb, rfl⟩)
    exact le_trans h1 (List.le_sum_of_mem (List.mem_map.mpr ⟨row, hrow, rfl⟩))

/-- **`smith`'s result is diagonal** (rows `< D`, columns `< B`). -/
theorem smith_diag (M : Mat) (D B : ℕ) (hM : M.length = D) (hMr : ∀ row ∈ M, row.length = B) :
    ∀ a b, a < D → b < B → a ≠ b → (smith M D B).1.at a b = 0 := by
  have hinv := smith_inv M D B hM hMr
  suffices h : Cleared (smith M D B).1 D B (min D B) from
    fun a b ha hb hab => h a b ha hb hab (by omega)
  unfold smith
  have h0 := init_inv M D B hM hMr
  suffices ∀ (n : ℕ) (s : Mat × Mat × Mat), n ≤ min D B → SInv M D B s → Cleared s.1 D B 0 →
      SInv M D B ((List.range n).foldl (fun s t =>
        pivot D B t (2 + (s.1.map fun r => (r.map Int.natAbs).sum).sum) s) s) ∧
      Cleared ((List.range n).foldl (fun s t =>
        pivot D B t (2 + (s.1.map fun r => (r.map Int.natAbs).sum).sum) s) s).1 D B n from
    (this (min D B) _ le_rfl h0 (fun a b _ _ _ h => by omega)).2
  intro n
  induction n with
  | zero => intro s _ h hC; exact ⟨h, hC⟩
  | succ n ih =>
    intro s hn h hC
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih s (by omega) h hC
    refine ⟨pivot_inv (by omega) (by omega) _ _ h1, pivot_cleared (by omega) (by omega) _ _ h1 h2 ?_⟩
    intro ij _
    exact Nat.lt_of_le_of_lt (natAbs_at_le_sum _ _ _) (by omega)

end Risch.S2b.RadDyn
