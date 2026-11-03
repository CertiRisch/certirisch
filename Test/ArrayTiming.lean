import Risch

/-!
# Array-based elimination: correctness and timing (ADR 0005 P10a.1)

The 10-column system of P9's path test 1 (`Test/LimIntE2E.lean`, `sys1`), over `k = ℚ(x)`: the
LinearConstraints row `c₁·(−1/x) = 0` (not constant) and the eight constant output rows of the
Liouvillian stage, in unknowns `(c₀, c₁, e₀, …, e₇)`. On it P6's closure-based `kernel` did not
finish in 10 minutes (P9 status).

Here the array versions run on the **whole** system:
1. `constantSystemArr` (not only on the non-constant row, as P9's test had to);
2. `kernelArr`: the kernel is spanned by P9's witness solution `(1, 0, 1, 0, 0, 1, 0, 0, 1, 0)`
   and the free unknown `e₇`; every kernel vector has `c₁ = 0`, `e₂ = 0`, `e₆ = c₀` (the
   constraints P9's witness combinations certify);
3. `solveArr`: a consistent system is solved, and an inconsistent one returns a checked
   inconsistency vector.

Negative controls: a wrong vector is not in the kernel; a wrong solution fails; the
`ConstantSystem` output is checked constant. The time bound is enforced by
`scripts/array_timing.py` (which also runs the closure-based control and expects it to time out).
-/

namespace Risch.ArrayTiming

open Risch Risch.Linear
open scoped Differential

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CompPoly.CPolynomial.C 1)⟩
  body

def x : k := Frac.X

/-- The system: the LinearConstraints row, then the eight output rows (all with right side 0). -/
def rows : List (List k) :=
  [[0, -1 / x, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, -1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]

def sys : List (EqnArr k) := rows.map fun r => (r.toArray, 0)

/-- 1. ConstantSystem on the whole system. -/
def cs : List (EqnArr k) := withDx (constantSystemArr 10 sys)

-- every coefficient and right side is constant
#guard withDx (cs.all fun e => (List.finRange 10).all fun j => (Arr.toVec 10 e.1 j)′ == 0)
#guard cs.all fun e => e.2 == 0

/-- 2. The kernel. -/
def ker : List (Array k) := kernelArr cs.length 10 (cs.map (·.1)).toArray

def sol : List k := [1, 0, 1, 0, 0, 1, 0, 0, 1, 0]

def inKer (v : List k) : Bool :=
  cs.all fun e => ((List.finRange 10).map fun j => Arr.toVec 10 e.1 j * v.getD j 0).sum == 0

#guard ker.length == 2
#guard ker.all fun v => inKer v.toList
#guard ker.map (·.toList) == [sol, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
-- P9's constraints: `c₁ = 0`, `e₂ = 0`, `e₆ = c₀`
#guard ker.all fun v => v.getD 1 0 == 0 && v.getD 4 0 == 0 && v.getD 8 0 == v.getD 0 0
-- negative control: `e₆ = 2` is not in the kernel
#guard !inKer [1, 0, 1, 0, 0, 1, 0, 0, 2, 0]

/-- 3. `solveArr`: `cs·y = cs·sol` (consistent) and `cs·y = e₀` (inconsistent: no kernel-free
right side). -/
def A : Array (Array k) := (cs.map (·.1)).toArray
def m : ℕ := cs.length
def rhs (v : List k) : Array k :=
  (cs.map fun e => ((List.finRange 10).map fun j => Arr.toVec 10 e.1 j * v.getD j 0).sum).toArray
def solves (y : Array k) (u : Array k) : Bool :=
  (List.finRange m).all fun i =>
    ((List.finRange 10).map fun j => Arr.toMatrix m 10 A i j * Arr.toVec 10 y j).sum ==
      Arr.toVec m u i

#guard match solveArr m 10 A (rhs sol) with
  | .inl y => solves y (rhs sol)
  | .inr _ => false
-- a right side outside the column space (`1` at a zero row): an inconsistency vector `y` with
-- `yᵀA = 0`, `y·u ≠ 0`
#guard (cs.getD 1 (#[], 0)).1.all (· == 0)
def bad : Array k := (List.replicate m (0 : k) |>.set 1 1).toArray
#guard match solveArr m 10 A bad with
  | .inl _ => false
  | .inr y =>
    (List.finRange 10).all (fun j =>
      ((List.finRange m).map fun i => Arr.toVec m y i * Arr.toMatrix m 10 A i j).sum == 0) &&
    ((List.finRange m).map fun i => Arr.toVec m y i * Arr.toVec m bad i).sum != 0
-- negative control: a wrong solution fails the check
#guard !solves (sol.set 8 2).toArray (rhs sol)

end Risch.ArrayTiming
