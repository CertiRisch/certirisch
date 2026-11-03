import Risch.Linear.Arr

/-!
# Elimination with a rational matrix (ADR 0005 P10c, O3)

The pipeline's final solve and `limitedIntegrateX`'s solve have a **constant** matrix (its
entries are rationals of `K`) and a right-hand side in `K`. `solveArrQ ι` runs `solveArr`'s
recursion with the matrix over `ℚ`: the pivot and the multipliers are computed in `ℚ`, and only
the right-hand side and the back substitution are computed in `K` (through `ι : ℚ →+* K`).

The rational matrix is a **witness** (CLAUDE.md rule 9c): an unverified reader `toQ` proposes it,
and `ratWitnessOk` checks it entrywise (`ι (B i j) = A i j`). `solveSel` uses `solveArrQ` on a
passing witness and `solveArr` otherwise.

* `solveArrQ_map`: `solveArrQ ι` on `B` agrees with P6's `solve` on `B` mapped by `ι`.
* `solveArrQ_eq` (**O3 agreement**): with a passing witness, `solveArrQ` agrees with `solveArr`.
* `solveSel_eq`: `solveSel` agrees with `solveArr` for **any** `toQ`, so the call sites keep every
  lemma proved about `solveArr`.
-/

namespace Risch.Linear

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- **`solveArr` with the matrix over `ℚ`** (O3): the same recursion and pivot choice; the
right-hand side is updated in `K` by `U i − ι (c i) * U p`. -/
def solveArrQ (ι : ℚ →+* K) : (m n : ℕ) → Array (Array ℚ) → Array K → Array K ⊕ Array K
  | m, 0, _, u =>
    match findFin (fun i : Fin m => Arr.toVec m u i ≠ 0) with
    | some i => .inr (Array.ofFn (Pi.single i 1))
    | none => .inl #[]
  | 0, n + 1, _, _ => .inl (Array.ofFn fun _ : Fin (n + 1) => (0 : K))
  | m + 1, n + 1, B, u =>
    let M := Arr.toMatrix (m + 1) (n + 1) B
    let U := Arr.toVec (m + 1) u
    match findFin (fun i => M i 0 ≠ 0) with
    | none =>
      match solveArrQ ι (m + 1) n (Arr.ofMatrix fun i j => M i j.succ) u with
      | .inl x => .inl (Array.ofFn (Fin.cons (0 : K) (Arr.toVec n x)))
      | .inr y => .inr y
    | some p =>
      let c : Fin m → ℚ := Arr.toVec m (Array.ofFn fun i : Fin m => M (p.succAbove i) 0 / M p 0)
      match solveArrQ ι m n (Arr.ofMatrix fun i j => M (p.succAbove i) j.succ - c i * M p j.succ)
          (Array.ofFn fun i => U (p.succAbove i) - ι (c i) * U p) with
      | .inl x => .inl (Array.ofFn (Fin.cons
          ((U p - ∑ j, ι (M p j.succ) * Arr.toVec n x j) / ι (M p 0)) (Arr.toVec n x)))
      | .inr y => .inr (Array.ofFn (p.insertNth (-∑ i, Arr.toVec m y i * ι (c i))
          (Arr.toVec m y)))

/-- **`solveArrQ` is `solve` on the mapped matrix.** -/
theorem solveArrQ_map (ι : ℚ →+* K) : ∀ (m n : ℕ) (B : Array (Array ℚ)) (u : Array K),
    (solveArrQ ι m n B u).map (Arr.toVec n) (Arr.toVec m) =
      solve m n ((Arr.toMatrix m n B).map ι) (Arr.toVec m u)
  | m, 0, B, u => by
    unfold solveArrQ solve
    cases findFin (fun i : Fin m => Arr.toVec m u i ≠ 0) with
    | some i => simp [-eq_ratCast]
    | none => simp only [Sum.map_inl]; exact congrArg Sum.inl (Subsingleton.elim _ _)
  | 0, n + 1, B, u => by
    unfold solveArrQ solve
    simp only [Sum.map_inl, Arr.toVec_ofFn]
    rfl
  | m + 1, n + 1, B, u => by
    unfold solveArrQ solve
    have hpiv : findFin (fun i => (Arr.toMatrix (m + 1) (n + 1) B).map ι i 0 ≠ 0) =
        findFin (fun i => Arr.toMatrix (m + 1) (n + 1) B i 0 ≠ 0) := by
      simp only [Matrix.map_apply, map_ne_zero]
    simp only
    rw [hpiv]
    cases findFin (fun i => Arr.toMatrix (m + 1) (n + 1) B i 0 ≠ 0) with
    | none =>
      simp only
      have ih := solveArrQ_map ι (m + 1) n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) B i j.succ) u
      rw [Arr.toMatrix_ofMatrix] at ih
      have hA : Matrix.map (fun (i : Fin (m + 1)) (j : Fin n) =>
            Arr.toMatrix (m + 1) (n + 1) B i j.succ) ι =
          fun (i : Fin (m + 1)) (j : Fin n) => (Arr.toMatrix (m + 1) (n + 1) B).map ι i j.succ := rfl
      rw [hA] at ih
      rw [← ih]
      cases solveArrQ ι (m + 1) n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) B i j.succ) u with
      | inl x => simp [-eq_ratCast]
      | inr y => simp [-eq_ratCast]
    | some p =>
      simp only [Arr.toVec_ofFn]
      have ih := solveArrQ_map ι m n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) j.succ -
          Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) B p 0 *
            Arr.toMatrix (m + 1) (n + 1) B p j.succ)
        (Array.ofFn fun i => Arr.toVec (m + 1) u (p.succAbove i) -
          ι (Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 /
            Arr.toMatrix (m + 1) (n + 1) B p 0) * Arr.toVec (m + 1) u p)
      rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at ih
      have hA : Matrix.map (fun (i : Fin m) (j : Fin n) =>
              Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) j.succ -
                Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 /
                  Arr.toMatrix (m + 1) (n + 1) B p 0 * Arr.toMatrix (m + 1) (n + 1) B p j.succ) ι =
          fun (i : Fin m) (j : Fin n) => (Arr.toMatrix (m + 1) (n + 1) B).map ι (p.succAbove i) j.succ -
            (Arr.toMatrix (m + 1) (n + 1) B).map ι (p.succAbove i) 0 /
              (Arr.toMatrix (m + 1) (n + 1) B).map ι p 0 *
                (Arr.toMatrix (m + 1) (n + 1) B).map ι p j.succ := by
        funext i j
        show ι (_ - _ / _ * _) = _
        simp only [map_sub, map_mul, map_div₀, Matrix.map_apply]
      have hu : (fun i => Arr.toVec (m + 1) u (p.succAbove i) -
            ι (Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 /
              Arr.toMatrix (m + 1) (n + 1) B p 0) * Arr.toVec (m + 1) u p) =
          fun i => Arr.toVec (m + 1) u (p.succAbove i) -
            (Arr.toMatrix (m + 1) (n + 1) B).map ι (p.succAbove i) 0 /
              (Arr.toMatrix (m + 1) (n + 1) B).map ι p 0 * Arr.toVec (m + 1) u p := by
        funext i
        simp only [map_div₀, Matrix.map_apply]
      have ih' := ih.trans (congrArg₂ (solve m n) hA hu)
      rw [← ih']
      cases solveArrQ ι m n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) j.succ -
          Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) B p 0 *
            Arr.toMatrix (m + 1) (n + 1) B p j.succ)
        (Array.ofFn fun i => Arr.toVec (m + 1) u (p.succAbove i) -
          ι (Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 /
            Arr.toMatrix (m + 1) (n + 1) B p 0) * Arr.toVec (m + 1) u p) with
      | inl x => simp [Matrix.map_apply, map_div₀, -eq_ratCast]
      | inr y => simp [Matrix.map_apply, map_div₀, -eq_ratCast]

/-- The candidate rational matrix passes its check: `ι (B i j) = A i j` for every entry. -/
def ratWitnessOk (ι : ℚ →+* K) (m n : ℕ) (A : Array (Array K)) (B : Array (Array ℚ)) : Bool :=
  decide (∀ i : Fin m, ∀ j : Fin n, ι ((B.getD i #[]).getD j 0) = (A.getD i #[]).getD j 0)

theorem ratWitnessOk_toMatrix (ι : ℚ →+* K) {m n : ℕ} {A : Array (Array K)}
    {B : Array (Array ℚ)} (hB : ratWitnessOk ι m n A B = true) :
    (Arr.toMatrix m n B).map ι = Arr.toMatrix m n A := by
  unfold ratWitnessOk at hB
  funext i j
  exact of_decide_eq_true hB i j

/-- **O3 agreement**: with any passing witness, `solveArrQ` agrees with `solveArr`. -/
theorem solveArrQ_eq (ι : ℚ →+* K) (m n : ℕ) (A : Array (Array K)) (B : Array (Array ℚ))
    (u : Array K) (hB : ratWitnessOk ι m n A B = true) :
    (solveArrQ ι m n B u).map (Arr.toVec n) (Arr.toVec m) =
      (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m) := by
  rw [solveArrQ_map, solveArr_eq, ratWitnessOk_toMatrix ι hB]

/-- **The selecting solve** used at the call sites: `solveArrQ` on a witness that `toQ` proposes
and `ratWitnessOk` accepts, else `solveArr`. -/
def solveSel (ι : ℚ →+* K) (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K)) (u : Array K) :
    Array K ⊕ Array K :=
  match A.mapM fun row => row.mapM toQ with
  | some B => if ratWitnessOk ι m n A B then solveArrQ ι m n B u else solveArr m n A u
  | none => solveArr m n A u

/-- **`solveSel` agrees with `solveArr` for any `toQ`**: an unverified reader cannot change the
answer, only the speed. -/
theorem solveSel_eq (ι : ℚ →+* K) (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K))
    (u : Array K) :
    (solveSel ι toQ m n A u).map (Arr.toVec n) (Arr.toVec m) =
      (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m) := by
  unfold solveSel
  split
  · split
    · exact solveArrQ_eq ι m n A _ u ‹_›
    · rfl
  · rfl

end Risch.Linear
