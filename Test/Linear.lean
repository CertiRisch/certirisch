import Risch

/-!
# Tests for exact linear algebra and ConstantSystem (ADR 0005, P6)

* A runtime validator `validSolve` checks `solve`'s output (`A x = u`, or `yᵀA = 0` and
  `y·u ≠ 0`); `#guard` on consistent, inconsistent, underdetermined and zero-column systems
  over `ℚ`. **Negative controls**: a wrong solution, a certificate with `yᵀA ≠ 0`, and the
  adversarial `y = 0` (which satisfies `yᵀA = 0`) are rejected.
* `kernel`: every vector is in the kernel; the expected count on examples; a non-kernel vector
  is rejected.
* ConstantSystem over `ℚ(x)` (`Frac ℚ` with `d/dx`, computable): `x₀ + x·x₁ = 0` has only the
  constant solution `0` (the constant system's kernel is empty); `x₀ − x₁ = 0` keeps `(1, 1)`;
  `x₀ = x` has a non-constant right-hand side (no constant solution).
-/

namespace Risch.LinearTest

open Risch Risch.Linear Matrix
open scoped Differential

def validSolve {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (u : Fin m → ℚ) :
    (Fin n → ℚ) ⊕ (Fin m → ℚ) → Bool
  | .inl x => decide (A *ᵥ x = u)
  | .inr y => decide (y ᵥ* A = 0) && decide (y ⬝ᵥ u ≠ 0)

def A1 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 4]
def A2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]
def A3 : Matrix (Fin 2) (Fin 3) ℚ := !![0, 1, 1; 0, 2, 3]

-- consistent (unique), inconsistent, consistent (rank 1), zero first column
#guard validSolve A1 ![5, 6] (solve 2 2 A1 ![5, 6])
#guard (solve 2 2 A2 ![1, 3]).isRight && validSolve A2 ![1, 3] (solve 2 2 A2 ![1, 3])
#guard (solve 2 2 A2 ![1, 2]).isLeft && validSolve A2 ![1, 2] (solve 2 2 A2 ![1, 2])
#guard validSolve A3 ![1, 1] (solve 2 3 A3 ![1, 1])
-- no unknowns: `0 = 1` is inconsistent, `0 = 0` is not
#guard (solve 1 0 (0 : Matrix (Fin 1) (Fin 0) ℚ) ![1]).isRight
#guard (solve 1 0 (0 : Matrix (Fin 1) (Fin 0) ℚ) ![0]).isLeft

-- Negative controls: the validator rejects
#guard !validSolve A1 ![5, 6] (.inl ![1, 1])          -- a wrong solution
#guard !validSolve A2 ![1, 3] (.inr ![1, 1])          -- yᵀA ≠ 0
#guard !validSolve A2 ![1, 3] (.inr ![0, 0])          -- adversarial: y = 0, so y·u = 0
#guard !validSolve A2 ![1, 2] (.inr ![2, -1])         -- yᵀA = 0 but y·u = 0 (consistent)

-- kernel
#guard (kernel 2 2 A1).length = 0
#guard (kernel 2 2 A2).length = 1 && (kernel 2 2 A2).all fun v => decide (A2 *ᵥ v = 0)
#guard (kernel 2 3 A3).length = 1 && (kernel 2 3 A3).all fun v => decide (A3 *ᵥ v = 0)
#guard !decide (A2 *ᵥ ![1, 1] = 0)                      -- control: not a kernel vector

/-! ## ConstantSystem over `ℚ(x)` -/

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

/-- `ℚ(x)` with `d/dx`, computable (test-local, through `letI`). -/
def withDx {α : Type} (k : [Differential (Frac ℚ)] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C 1)⟩
  k

def x : Frac ℚ := Frac.X

def isConst [Differential (Frac ℚ)] (a : Frac ℚ) : Bool := decide (a′ = 0)

def allConst [Differential (Frac ℚ)] {n : ℕ} (E : List (Eqn (Frac ℚ) n)) : Bool :=
  E.all fun e => (List.finRange n).all fun k => isConst (e.1 k)

def toMat {n : ℕ} (E : List (Eqn (Frac ℚ) n)) : Matrix (Fin E.length) (Fin n) (Frac ℚ) :=
  fun i => (E.get i).1

-- `x₀ + x·x₁ = 0`: the constant system has constant entries and only the zero solution
#guard withDx (allConst (constantSystem [(![1, x], 0)]))
#guard withDx ((kernel _ 2 (toMat (constantSystem [(![1, x], (0 : Frac ℚ))]))).length = 0)
-- control: `x₀ − x₁ = 0` is already constant and keeps `(1, 1)`
#guard withDx ((kernel _ 2 (toMat (constantSystem [(![1, -1], (0 : Frac ℚ))]))).length = 1)
-- `x₀ = x`: a non-constant right-hand side remains (no constant solution)
#guard withDx ((constantSystem [(![(1 : Frac ℚ)], x)]).any fun e => !isConst e.2)

end Risch.LinearTest
