import Risch.Linear.Solve
import Risch.Linear.ConstantSystem

/-!
# Array-based elimination (ADR 0005 P10a.1)

P6's `kernel`, `solve` and `constantSystem` build each eliminated matrix as a closure over the
previous one, so evaluation repeats work exponentially in the number of columns (P9 status).
The versions here materialize every intermediate matrix as an `Array` (`Array.ofFn`), and are
proved equal to P6's (`kernelArr_eq`, `solveArr_eq`, `constantSystemArr_eq`), which carries the
spec lemmas over.
-/

namespace Risch.Linear

open Matrix
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K]

/-- A matrix as rows of an array (missing entries read as `0`). -/
def Arr.toMatrix (m n : ℕ) (A : Array (Array K)) : Matrix (Fin m) (Fin n) K :=
  fun i j => (A.getD i #[]).getD j 0

/-- A vector from an array. -/
def Arr.toVec (n : ℕ) (v : Array K) : Fin n → K := fun j => v.getD j 0

/-- A matrix materialized as an array of arrays. -/
def Arr.ofMatrix {m n : ℕ} (M : Fin m → Fin n → K) : Array (Array K) :=
  Array.ofFn fun i => Array.ofFn fun j => M i j

omit [DecidableEq K] in
@[simp] theorem Arr.toVec_ofFn {n : ℕ} (f : Fin n → K) : Arr.toVec n (Array.ofFn f) = f := by
  funext j
  simp [Arr.toVec, Array.getD_eq_getD_getElem?, j.2]

omit [DecidableEq K] in
@[simp] theorem Arr.toMatrix_ofMatrix {m n : ℕ} (M : Fin m → Fin n → K) :
    Arr.toMatrix m n (Arr.ofMatrix M) = M := by
  funext i j
  simp [Arr.toMatrix, Arr.ofMatrix, Array.getD_eq_getD_getElem?, i.2, j.2]

/-- **Array-based `kernel`** (P10a.1). -/
def kernelArr : (m n : ℕ) → Array (Array K) → List (Array K)
  | _, 0, _ => []
  | 0, n + 1, _ => (List.finRange (n + 1)).map fun j => Array.ofFn (Pi.single j (1 : K))
  | m + 1, n + 1, A =>
    let M := Arr.toMatrix (m + 1) (n + 1) A
    match findFin (fun i => M i 0 ≠ 0) with
    | none => Array.ofFn (Pi.single (0 : Fin (n + 1)) (1 : K)) ::
        (kernelArr (m + 1) n (Arr.ofMatrix fun i j => M i j.succ)).map
          fun v => Array.ofFn (Fin.cons (0 : K) (Arr.toVec n v))
    | some p =>
      let c : Fin m → K := fun i => M (p.succAbove i) 0 / M p 0
      (kernelArr m n (Arr.ofMatrix fun i j => M (p.succAbove i) j.succ - c i * M p j.succ)).map
        fun v => Array.ofFn (Fin.cons (-(∑ j, M p j.succ * Arr.toVec n v j) / M p 0)
          (Arr.toVec n v))

/-- **Agreement with P6's `kernel`**, which carries `kernel_spec` over. -/
theorem kernelArr_eq : ∀ (m n : ℕ) (A : Array (Array K)),
    (kernelArr m n A).map (Arr.toVec n) = kernel m n (Arr.toMatrix m n A)
  | _, 0, _ => by simp [kernelArr, kernel]
  | 0, n + 1, A => by simp [kernelArr, kernel, Function.comp_def]
  | m + 1, n + 1, A => by
    unfold kernelArr kernel
    simp only
    cases findFin (fun i => Arr.toMatrix (m + 1) (n + 1) A i 0 ≠ 0) with
    | none =>
      have ih := kernelArr_eq (m + 1) n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A i j.succ)
      rw [Arr.toMatrix_ofMatrix] at ih
      simp only [List.map_cons, Arr.toVec_ofFn, List.map_map, Function.comp_def]
      rw [← ih, List.map_map]
      rfl
    | some p =>
      have ih := kernelArr_eq m n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
          Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
            Arr.toMatrix (m + 1) (n + 1) A p j.succ)
      rw [Arr.toMatrix_ofMatrix] at ih
      simp only [List.map_map, Function.comp_def, Arr.toVec_ofFn]
      rw [← ih, List.map_map]
      rfl

/-- `kernelArr` with the pivot inverted once per level and the row factors computed once per row. -/
def kernelArrI : (m n : ℕ) → Array (Array K) → List (Array K)
  | _, 0, _ => []
  | 0, n + 1, _ => (List.finRange (n + 1)).map fun j => Array.ofFn (Pi.single j (1 : K))
  | m + 1, n + 1, A =>
    let M := Arr.toMatrix (m + 1) (n + 1) A
    match findFin (fun i => M i 0 ≠ 0) with
    | none => Array.ofFn (Pi.single (0 : Fin (n + 1)) (1 : K)) ::
        (kernelArrI (m + 1) n (Arr.ofMatrix fun i j => M i j.succ)).map
          fun v => Array.ofFn (Fin.cons (0 : K) (Arr.toVec n v))
    | some p =>
      let ip := (M p 0)⁻¹
      let cs : Array K := Array.ofFn fun i : Fin m => M (p.succAbove i) 0 * ip
      (kernelArrI m n (Arr.ofMatrix fun i j => M (p.succAbove i) j.succ - cs.getD i 0 * M p j.succ)).map
        fun v => Array.ofFn (Fin.cons (-(∑ j, M p j.succ * Arr.toVec n v j) * ip) (Arr.toVec n v))

theorem kernelArr_eq_I_apply : ∀ (m n : ℕ) (A : Array (Array K)), kernelArr m n A = kernelArrI m n A
  | _, 0, _ => by simp [kernelArr, kernelArrI]
  | 0, n + 1, A => by simp [kernelArr, kernelArrI]
  | m + 1, n + 1, A => by
    unfold kernelArr kernelArrI
    simp only
    cases findFin (fun i => Arr.toMatrix (m + 1) (n + 1) A i 0 ≠ 0) with
    | none =>
      simp only
      rw [kernelArr_eq_I_apply (m + 1) n]
    | some p =>
      simp only
      have hA : (Arr.ofMatrix fun (i : Fin m) (j : Fin n) => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
            Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
              Arr.toMatrix (m + 1) (n + 1) A p j.succ) =
          Arr.ofMatrix fun (i : Fin m) (j : Fin n) => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
            (Array.ofFn fun i : Fin m => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 *
              (Arr.toMatrix (m + 1) (n + 1) A p 0)⁻¹).getD i 0 * Arr.toMatrix (m + 1) (n + 1) A p j.succ := by
        congr 1; funext i j
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
        simp [i.2, div_eq_mul_inv]
      rw [hA, kernelArr_eq_I_apply m n]
      refine List.map_congr_left fun v _ => ?_
      rw [div_eq_mul_inv]


/-- **`kernelArr = kernelArrI`** (ADR 0062 §2.29.19: one inverse per pivot instead of one division per entry;
compiled code only). -/
@[csimp] theorem kernelArr_eq_I : @kernelArr = @kernelArrI := by
  funext K _ _ m n A
  exact kernelArr_eq_I_apply m n A

/-- **Array-based `solve`** (P10a.1). -/
def solveArr : (m n : ℕ) → Array (Array K) → Array K → Array K ⊕ Array K
  | m, 0, _, u =>
    match findFin (fun i : Fin m => Arr.toVec m u i ≠ 0) with
    | some i => .inr (Array.ofFn (Pi.single i 1))
    | none => .inl #[]
  | 0, n + 1, _, _ => .inl (Array.ofFn fun _ : Fin (n + 1) => (0 : K))
  | m + 1, n + 1, A, u =>
    let M := Arr.toMatrix (m + 1) (n + 1) A
    let U := Arr.toVec (m + 1) u
    match findFin (fun i => M i 0 ≠ 0) with
    | none =>
      match solveArr (m + 1) n (Arr.ofMatrix fun i j => M i j.succ) u with
      | .inl x => .inl (Array.ofFn (Fin.cons (0 : K) (Arr.toVec n x)))
      | .inr y => .inr y
    | some p =>
      -- O2 (P10c): the multipliers are computed once (an array), not once per column
      let c : Fin m → K := Arr.toVec m (Array.ofFn fun i : Fin m => M (p.succAbove i) 0 / M p 0)
      match solveArr m n (Arr.ofMatrix fun i j => M (p.succAbove i) j.succ - c i * M p j.succ)
          (Array.ofFn fun i => U (p.succAbove i) - c i * U p) with
      | .inl x => .inl (Array.ofFn (Fin.cons ((U p - ∑ j, M p j.succ * Arr.toVec n x j) / M p 0)
          (Arr.toVec n x)))
      | .inr y => .inr (Array.ofFn (p.insertNth (-∑ i, Arr.toVec m y i * c i) (Arr.toVec m y)))

/-- **Agreement with P6's `solve`**, which carries `solve_spec` over. -/
theorem solveArr_eq : ∀ (m n : ℕ) (A : Array (Array K)) (u : Array K),
    (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m) =
      solve m n (Arr.toMatrix m n A) (Arr.toVec m u)
  | m, 0, A, u => by
    unfold solveArr solve
    cases findFin (fun i : Fin m => Arr.toVec m u i ≠ 0) with
    | some i => simp
    | none => simp only [Sum.map_inl]; exact congrArg Sum.inl (Subsingleton.elim _ _)
  | 0, n + 1, A, u => by
    unfold solveArr solve
    simp only [Sum.map_inl, Arr.toVec_ofFn]
    rfl
  | m + 1, n + 1, A, u => by
    unfold solveArr solve
    simp only
    cases findFin (fun i => Arr.toMatrix (m + 1) (n + 1) A i 0 ≠ 0) with
    | none =>
      simp only
      have ih := solveArr_eq (m + 1) n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A i j.succ) u
      rw [Arr.toMatrix_ofMatrix] at ih
      rw [← ih]
      cases solveArr (m + 1) n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A i j.succ) u with
      | inl x => simp
      | inr y => simp
    | some p =>
      simp only [Arr.toVec_ofFn]
      have ih := solveArr_eq m n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
          Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
            Arr.toMatrix (m + 1) (n + 1) A p j.succ)
        (Array.ofFn fun i => Arr.toVec (m + 1) u (p.succAbove i) -
          Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
            Arr.toVec (m + 1) u p)
      rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at ih
      rw [← ih]
      cases solveArr m n
        (Arr.ofMatrix fun i j => Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
          Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
            Arr.toMatrix (m + 1) (n + 1) A p j.succ)
        (Array.ofFn fun i => Arr.toVec (m + 1) u (p.succAbove i) -
          Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 / Arr.toMatrix (m + 1) (n + 1) A p 0 *
            Arr.toVec (m + 1) u p) with
      | inl x => simp
      | inr y => simp

section ConstantSystem

variable [Differential K]

/-- An equation of `ConstantSystem` in array form. -/
abbrev EqnArr (K : Type*) := Array K × K

/-- The equation an array equation stands for. -/
def EqnArr.toEqn (n : ℕ) (e : EqnArr K) : Eqn K n := (Arr.toVec n e.1, e.2)

/-- One step of `ConstantSystem`, materialized (`csStep`). -/
def csStepArr (n : ℕ) (j : Fin n) (E : List (EqnArr K)) : List (EqnArr K) :=
  match E.find? (fun e => (Arr.toVec n e.1 j)′ ≠ 0) with
  | none => E
  | some e =>
    let R1 : Fin n → K := fun k => (Arr.toVec n e.1 k)′ / (Arr.toVec n e.1 j)′
    let R2 : K := e.2′ / (Arr.toVec n e.1 j)′
    (Array.ofFn R1, R2) :: E.map fun f =>
      (Array.ofFn fun k => Arr.toVec n f.1 k - Arr.toVec n f.1 j * R1 k,
        f.2 - Arr.toVec n f.1 j * R2)

theorem csStepArr_eq (n : ℕ) (j : Fin n) (E : List (EqnArr K)) :
    (csStepArr n j E).map (EqnArr.toEqn n) = csStep j (E.map (EqnArr.toEqn n)) := by
  unfold csStepArr csStep
  rw [List.find?_map]
  have e1 : ((fun e : Eqn K n => decide ((e.1 j)′ ≠ 0)) ∘ EqnArr.toEqn n) =
      fun e => decide ((Arr.toVec n e.1 j)′ ≠ 0) := rfl
  rw [e1]
  cases E.find? (fun e => (Arr.toVec n e.1 j)′ ≠ 0) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, List.map_cons, List.map_map, Function.comp_def]
    simp [EqnArr.toEqn, Arr.toVec_ofFn]

/-- Columns `0, …, j−1` (`csAux`). -/
def csAuxArr (n : ℕ) : ℕ → List (EqnArr K) → List (EqnArr K)
  | 0, E => E
  | j + 1, E => if h : j < n then csStepArr n ⟨j, h⟩ (csAuxArr n j E) else csAuxArr n j E

theorem csAuxArr_eq (n : ℕ) : ∀ (j : ℕ) (E : List (EqnArr K)),
    (csAuxArr n j E).map (EqnArr.toEqn n) = csAux j (E.map (EqnArr.toEqn n))
  | 0, E => rfl
  | j + 1, E => by
    unfold csAuxArr csAux
    split_ifs
    · rw [csStepArr_eq, csAuxArr_eq n j]
    · exact csAuxArr_eq n j E

/-- **Array-based `constantSystem`** (P10a.1). -/
def constantSystemArr (n : ℕ) (E : List (EqnArr K)) : List (EqnArr K) := csAuxArr n n E

/-- **Agreement with P6's `constantSystem`**, which carries `constantSystem_spec` over. -/
theorem constantSystemArr_eq (n : ℕ) (E : List (EqnArr K)) :
    (constantSystemArr n E).map (fun e => (Arr.toVec n e.1, e.2)) =
      constantSystem (E.map fun e => (Arr.toVec n e.1, e.2)) :=
  csAuxArr_eq n n E

end ConstantSystem

end Risch.Linear
