import Risch.Linear.Arr

/-!
# `solve` through arrays, with `solve`'s interface

`solveF` is `solveArr` on the materialized matrix and vector, read back as functions. It is equal
to `solve` (`solveF_eq`, from `solveArr_eq`), so a producer can call it and keep `solve_spec`, but
it evaluates every intermediate matrix once instead of through nested closures (`solve` repeats
work exponentially in the number of columns; ADR 0054 amendment A item 5, L-2: `hermOf` on
`y² = x⁵ + 1` took 106 s through `solve`, 6 ms through `solveArr`).
-/

namespace Risch.Linear

variable {K : Type*} [Field K] [DecidableEq K]

/-- **`solve` through arrays.** -/
def solveF (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (u : Fin m → K) : (Fin n → K) ⊕ (Fin m → K) :=
  (solveArr m n (Arr.ofMatrix fun i j => A i j) (Array.ofFn u)).map (Arr.toVec n) (Arr.toVec m)

theorem solveF_eq (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (u : Fin m → K) :
    solveF m n A u = solve m n A u := by
  rw [solveF, solveArr_eq, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn]

/-- **`kernel` through arrays** (`kernelArr` on the materialized matrix, read back as functions). -/
def kernelF (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) : List (Fin n → K) :=
  (kernelArr m n (Arr.ofMatrix fun i j => A i j)).map (Arr.toVec n)

theorem kernelF_eq (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) : kernelF m n A = kernel m n A := by
  rw [kernelF, kernelArr_eq, Arr.toMatrix_ofMatrix]

end Risch.Linear
