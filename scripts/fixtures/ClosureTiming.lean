import Risch

/-!
# Negative control for `scripts/array_timing.py` (not a test file)

The same 10-column system as `Test/ArrayTiming.lean`, run through P6's closure-based
`constantSystem` and `kernel`. `scripts/array_timing.py` runs this file under the same time bound
as the array test and requires it to **time out**, which shows that the bound separates the two.
-/

namespace Risch.ClosureTiming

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

/-- P6's closure-based ConstantSystem and kernel on the whole system. -/
def cs : List (Eqn k 10) := withDx (constantSystem (sys.map fun e => (Arr.toVec 10 e.1, e.2)))
def mat : Matrix (Fin cs.length) (Fin 10) k := fun i j => (cs.get i).1 j
#eval (kernel cs.length 10 mat).length

end Risch.ClosureTiming
