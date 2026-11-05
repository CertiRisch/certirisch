import Risch.Run.LimIntXSpec

/-!
# P11b: the selecting solve stays in a subfield (statements v4, review L-1)

`solveArr_inl_mem`: Gaussian elimination on a matrix and right side with entries in a subfield `S`
returns a solution in `S` (as P10's `solveArrQ_inl_mem`). With `solveArrQ_inl_mem`, the selecting
solve `solveSel` does too (`solveSel_inl_mem`); for the constants, `solveSel_const_vec`.
-/

namespace Risch.P11b

open Risch.Run Risch.Linear
open scoped Differential

/-- **`solveArr`'s solution lies in any subfield containing the matrix and the right side.** -/
theorem solveArr_inl_mem {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) :
    ∀ (m n : ℕ) (A : Array (Array K)) (u : Array K),
      (∀ i j, Arr.toMatrix m n A i j ∈ S) → (∀ i, Arr.toVec m u i ∈ S) →
      ∀ (x : Array K), solveArr m n A u = .inl x → ∀ j, Arr.toVec n x j ∈ S
  | m, 0, A, u, _, _, x, h, j => j.elim0
  | 0, n + 1, A, u, _, _, x, h, j => by
    unfold solveArr at h
    cases h
    rw [Arr.toVec_ofFn]
    exact S.zero_mem
  | m + 1, n + 1, A, u, hA, hu, x, h, j => by
    unfold solveArr at h
    simp only at h
    split at h
    · split at h
      · rename_i x' hx'
        cases h
        rw [Arr.toVec_ofFn]
        refine Fin.cases S.zero_mem (fun j => ?_) j
        rw [Fin.cons_succ]
        refine solveArr_inl_mem S (m + 1) n _ u (fun i j => ?_) hu x' hx' j
        rw [Arr.toMatrix_ofMatrix]; exact hA _ _
      · cases h
    · rename_i p _
      split at h
      · rename_i x' hx'
        cases h
        have hc : ∀ i, Arr.toVec m (Array.ofFn fun i : Fin m =>
            Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 /
              Arr.toMatrix (m + 1) (n + 1) A p 0) i ∈ S := fun i => by
          rw [Arr.toVec_ofFn]; exact S.div_mem (hA _ _) (hA _ _)
        have ih := solveArr_inl_mem S m n _ _ (fun i j => by
            rw [Arr.toMatrix_ofMatrix]
            exact S.sub_mem (hA _ _) (S.mul_mem (hc i) (hA _ _)))
          (fun i => by
            rw [Arr.toVec_ofFn]
            exact S.sub_mem (hu _) (S.mul_mem (hc i) (hu _))) x' hx'
        rw [Arr.toVec_ofFn]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero]
          exact S.div_mem (S.sub_mem (hu p) (S.sum_mem fun j _ => S.mul_mem (hA _ _) (ih j)))
            (hA _ _)
        · rw [Fin.cons_succ]
          exact ih j
      · cases h

/-- **`solveSel`'s solution lies in any subfield containing the matrix and the right side.** -/
theorem solveSel_inl_mem {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) (ι : ℚ →+* K)
    (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K)) (u : Array K)
    (hA : ∀ i j, Arr.toMatrix m n A i j ∈ S) (hu : ∀ i, Arr.toVec m u i ∈ S)
    (x : Array K) (h : solveSel ι toQ m n A u = .inl x) : ∀ j, Arr.toVec n x j ∈ S := by
  unfold solveSel at h
  split at h
  · split at h
    · exact solveArrQ_inl_mem S ι m n _ u hu x h
    · exact solveArr_inl_mem S m n A u hA hu x h
  · exact solveArr_inl_mem S m n A u hA hu x h

/-- **L-1, in the form the drivers use** (`toVec`/`toMatrix`): a constant system has constant
solutions. -/
theorem solveSel_const_vec {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K]
    (ι : ℚ →+* K) (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K)) (u : Array K)
    (hA : ∀ i j, (Arr.toMatrix m n A i j)′ = 0) (hu : ∀ i, (Arr.toVec m u i)′ = 0)
    (x : Array K) (h : solveSel ι toQ m n A u = .inl x) : ∀ j, (Arr.toVec n x j)′ = 0 :=
  solveSel_inl_mem (Constants K) ι toQ m n A u hA hu x h

/-- `solveArr`'s solution has `n` entries. -/
theorem solveArr_inl_size {K : Type*} [Field K] [DecidableEq K] :
    ∀ (m n : ℕ) (A : Array (Array K)) (u : Array K) (x : Array K),
      solveArr m n A u = .inl x → x.size = n
  | m, 0, A, u, x, h => by
    unfold solveArr at h
    split at h
    · cases h
    · cases h; rfl
  | 0, n + 1, A, u, x, h => by
    unfold solveArr at h
    cases h
    simp
  | m + 1, n + 1, A, u, x, h => by
    unfold solveArr at h
    simp only at h
    split at h <;> split at h <;> cases h <;> simp

/-- `solveArrQ`'s solution has `n` entries. -/
theorem solveArrQ_inl_size {K : Type*} [Field K] [DecidableEq K] (ι : ℚ →+* K) :
    ∀ (m n : ℕ) (B : Array (Array ℚ)) (u : Array K) (x : Array K),
      solveArrQ ι m n B u = .inl x → x.size = n
  | m, 0, B, u, x, h => by
    unfold solveArrQ at h
    split at h
    · cases h
    · cases h; rfl
  | 0, n + 1, B, u, x, h => by
    unfold solveArrQ at h
    cases h
    simp
  | m + 1, n + 1, B, u, x, h => by
    unfold solveArrQ at h
    simp only at h
    split at h <;> split at h <;> cases h <;> simp

/-- `solveSel`'s solution has `n` entries. -/
theorem solveSel_inl_size {K : Type*} [Field K] [DecidableEq K] (ι : ℚ →+* K)
    (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K)) (u : Array K) (x : Array K)
    (h : solveSel ι toQ m n A u = .inl x) : x.size = n := by
  unfold solveSel at h
  split at h
  · split at h
    · exact solveArrQ_inl_size ι m n _ u x h
    · exact solveArr_inl_size m n A u x h
  · exact solveArr_inl_size m n A u x h

/-- An entry read with a default lies in any set containing the array and the default. -/
theorem getD_mem_of {α : Type*} (a : Array α) (P : α → Prop) (j : ℕ) (d : α) (hd : P d)
    (ha : ∀ c ∈ a, P c) : P (a.getD j d) := by
  unfold Array.getD
  split
  · exact ha _ (Array.getElem_mem _)
  · exact hd

/-- **The selecting solve stays in the constants** (statements v4 `solveSel_const`, review L-1):
a solution of a system whose matrix and right side are constants is constant. -/
theorem solveSel_const {K : Type} [Field K] [DecidableEq K] [Differential K] (ι : ℚ →+* K)
    (toQ : K → Option ℚ) (m k : ℕ) (A : Array (Array K)) (u : Array K)
    (hA : ∀ row ∈ A, ∀ c ∈ row, c′ = 0) (hu : ∀ c ∈ u, c′ = 0) (x : Array K)
    (h : Risch.Linear.solveSel ι toQ m k A u = .inl x) : ∀ c ∈ x, c′ = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  have hA' : ∀ i j, (Arr.toMatrix m k A i j)′ = 0 := fun i j =>
    getD_mem_of _ (fun c : K => c′ = 0) _ _ (Derivation.map_zero _)
      (getD_mem_of A (fun row => ∀ c ∈ row, c′ = 0) i #[] (fun c hc => by simp at hc) hA)
  have hu' : ∀ i, (Arr.toVec m u i)′ = 0 := fun i =>
    getD_mem_of u (fun c : K => c′ = 0) _ _ (Derivation.map_zero _) hu
  have h1 := solveSel_const_vec ι toQ m k A u hA' hu' x h
  have hs := solveSel_inl_size ι toQ m k A u x h
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
  have := h1 ⟨j, hs ▸ hj⟩
  simp only [Arr.toVec, Array.getD, hj, ↓reduceDIte] at this
  exact this

end Risch.P11b
