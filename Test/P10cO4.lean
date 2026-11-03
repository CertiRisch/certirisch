import Risch

/-!
# P10c O4: re-encoding an answer by its kernel (`reduceX`, `reduceAns`)

The pre-sign-off checklist rows of the O4 draft (ADR 0005 "P10c status 2"), machine-checked.
`reduceX_spec` proves that `Check` and `Spans` are preserved. The tests below cover these cases:

- **honest answers** of the level-0 pipeline:
  - `reduceX` actually shrinks them (otherwise O4 would be vacuous);
  - the shrunk answers still pass `ansCheckX`.
- **degenerate settings:**
  - an empty kernel (`r′ = 0`, one row `c = 0` per parameter);
  - `r = 0` and `s = 0` (the answer is kept);
  - `m = 0`;
  - a non-rational entry (the answer is kept).
- **forged data** (rule 9b):
  - a selector that is not a left inverse is rejected by `selOkQ`;
  - re-encoding with a vector that is **not** in the kernel gives an answer that fails
    `ansCheckX`, so `reduceAns_check`'s kernel hypothesis is needed.
-/

namespace Risch.Test.P10cO4

open Risch Risch.Run Risch.Rde Risch.Linear
open scoped Differential

abbrev K := Lvl 0
def x : K := Lvl.x 0
def T0 : Tower 0 := Tower.base
local instance : Differential K := ⟨T0.D⟩

def pa (g : Fin 2 → K) : Option (ParamRdeAns K 2) :=
  letI : Differential ℚ := ⟨0⟩
  pipeline (K := ℚ) 1 (fun _ y => some (constFieldAns 0 y)) g

def sz {m : ℕ} (a : ParamRdeAns K m) : ℕ × ℕ := (a.r, a.s)

/-- The pipeline answer, its size, the reduced size, and both checks. -/
def run (g : Fin 2 → K) : Option ((ℕ × ℕ) × (ℕ × ℕ) × Bool × Bool) :=
  (pa g).map fun a => (sz a, sz (reduceX g a), ansCheckX 0 g a, ansCheckX 0 g (reduceX g a))

-- honest answers: smaller, and still checked
#guard run ![1 / x, 1 / (x + 1)] == some ((5, 7), (1, 2), true, true)
#guard run ![1, -(1 / x)] == some ((6, 7), (2, 2), true, true)
#guard run ![x, x ^ 2] == some ((8, 11), (3, 2), true, true)
#guard run ![0, 0] == some ((6, 7), (3, 2), true, true)

-- degenerate: an empty kernel (`A = I₃`, `m = 1`, `r = 2`): `r′ = 0`, one row
def aI : ParamRdeAns K 1 := ⟨2, ![x, x ^ 2], 3, fun l j => if l.val = j.val then 1 else 0, 0⟩
#guard sz (reduceX ![1] aI) == (0, 1)
-- the remaining row is `c₀ = 0`
def rows {m : ℕ} (a : ParamRdeAns K m) : List (List K) := List.ofFn fun l => List.ofFn (a.A l)
#guard rows (reduceX ![1] aI) == [[1]]
-- `r = 0`: kept
def aR0 : ParamRdeAns K 1 := ⟨0, ![], 1, fun _ _ => 1, 0⟩
#guard sz (reduceX ![1] aR0) == (0, 1)
-- `s = 0`: the kernel is everything (`m + r ≥ r`): kept
def aS0 : ParamRdeAns K 1 := ⟨2, ![x, x ^ 2], 0, fun l => l.elim0, ![]⟩
#guard sz (reduceX ![1] aS0) == (2, 0)
-- `m = 0`: `[[1, 1]]` on `d`, kernel of dimension 1
def aM0 : ParamRdeAns K 0 := ⟨2, ![x, x ^ 2], 1, fun _ _ => 1, 0⟩
#guard sz (reduceX ![] aM0) == (1, 0)
-- a non-rational entry: kept (`[[x, 0, 0], [0, 1, 1]]`)
def aX : ParamRdeAns K 1 := ⟨2, ![x, x ^ 2], 2,
  ![![x, 0, 0], ![0, 1, 1]], 0⟩
#guard sz (reduceX ![1] aX) == (2, 2)
-- control: the same shape with a rational entry is reduced (kernel of dimension 1)
def aQ : ParamRdeAns K 1 := ⟨2, ![x, x ^ 2], 2,
  ![![1, 0, 0], ![0, 1, 1]], 0⟩
#guard sz (reduceX ![1] aQ) == (1, 1)

-- selectors: the computed one passes, forged ones are rejected
def VQ : List (Fin 3 → ℚ) := [![1, -1, 0], ![0, 0, 1]]
#guard selOkQ VQ (selQ VQ)
#guard !selOkQ VQ (fun _ _ => 0)
#guard !selOkQ VQ (fun i => if i.val = 0 then ![0, 0, 1] else ![1, 0, 0])

-- forged `V`: a vector that is not in the kernel breaks `Check` (the kernel hypothesis of
-- `reduceAns_check` is needed)
def g1 : Fin 2 → K := ![1 / x, 1 / (x + 1)]
def forged : Bool :=
  match pa g1 with
  | some a => ansCheckX 0 g1 (reduceAns g1 a 1 fun _ j => if j.val = 0 then 1 else 0)
  | none => true
#guard !forged

end Risch.Test.P10cO4
