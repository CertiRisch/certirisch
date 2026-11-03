import Risch

/-!
# P10c O3: elimination with a rational matrix (`solveSel`, `solveArrQ`)

The pre-sign-off checklist rows of the O3 draft (ADR 0005 "P10c status 2"), machine-checked.
`solveSel_eq` proves agreement with `solveArr` for every reader. These tests show that the `ℚ`
path is actually **taken** on rational input (otherwise O3 would be vacuous), and that it gives
the same answer as `solveArr`. They also show that the fallback is taken on non-rational or
forged input:
- **degenerate settings:** `m = 0`, `n = 0`, the zero matrix, a zero pivot in the first column;
- **forged witnesses** (rule 9b):
  - a reader that lies (every entry read as `7`);
  - a witness with a row too short where the true entry is nonzero (evidence outside the range
    `getD` reads);
  - a witness with a wrong entry beyond the checked range, which must be ignored;
- **honest controls:** a consistent and an inconsistent rational system with a right-hand side
  in `ℚ(x)`, both on the `ℚ` path and agreeing with `solveArr`.
-/

namespace Risch.Test.P10cO3

open Risch Risch.Run Risch.Linear

abbrev K := Lvl 0
def x : K := Lvl.x 0
def ι : ℚ →+* K := Rat.castHom K
def toQ : K → Option ℚ := ToRat.toRat?

def R (l : List (List ℚ)) : Array (Array K) := (l.map fun r => (r.map fun q => (q : K)).toArray).toArray
def V (l : List K) : Array K := l.toArray

/-- `solveSel` and `solveArr` give the same vectors. -/
def agree (m n : ℕ) (A : Array (Array K)) (u : Array K) : Bool :=
  decide ((solveSel ι toQ m n A u).map (Arr.toVec n) (Arr.toVec m) =
    (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m))

/-- The `ℚ` path is taken: the reader succeeds and the witness passes. -/
def qPath (m n : ℕ) (A : Array (Array K)) (rd : K → Option ℚ := toQ) : Bool :=
  match A.mapM fun row => row.mapM rd with
  | some B => ratWitnessOk ι m n A B
  | none => false

def kind : Array K ⊕ Array K → String
  | .inl _ => "inl" | .inr _ => "inr"

-- honest consistent system: `[[1, 2], [3, 4]]·v = (x, 1)`
def A1 : Array (Array K) := R [[1, 2], [3, 4]]
def u1 : Array K := V [x, 1]
#guard qPath 2 2 A1
#guard agree 2 2 A1 u1
#guard kind (solveSel ι toQ 2 2 A1 u1) == "inl"
-- the solution: `v = (1 − 2x, (3x − 1)/2)`
#guard decide ((solveSel ι toQ 2 2 A1 u1).map (Arr.toVec 2) (Arr.toVec 2) =
  .inl ![1 - 2 * x, (3 * x - 1) / 2])

-- honest inconsistent system: `[[1, 1], [2, 2]]·v = (x, 1)`
def A2 : Array (Array K) := R [[1, 1], [2, 2]]
#guard qPath 2 2 A2
#guard kind (solveSel ι toQ 2 2 A2 u1) == "inr"
#guard agree 2 2 A2 u1

-- a zero pivot in the first column (the column is skipped in `ℚ` exactly when in `K`)
def A3 : Array (Array K) := R [[0, 1], [0, 2]]
#guard qPath 2 2 A3
#guard agree 2 2 A3 (V [x, 2 * x])
#guard agree 2 2 A3 (V [x, 1])
-- the zero matrix
#guard agree 2 3 (R [[0, 0, 0], [0, 0, 0]]) (V [0, 0])
#guard agree 2 3 (R [[0, 0, 0], [0, 0, 0]]) (V [x, 0])
-- `m = 0`, `n = 0`
#guard agree 0 2 #[] #[]
#guard agree 2 0 (R [[], []]) (V [x, 0])
#guard agree 2 0 (R [[], []]) (V [0, 0])

-- **fallback**: a non-rational entry
def A4 : Array (Array K) := #[#[1, x], #[0, 1]]
#guard !qPath 2 2 A4
#guard agree 2 2 A4 u1
-- **forged reader**: every entry read as `7` is rejected by `ratWitnessOk`
#guard !qPath 2 2 A1 (fun _ => some 7)
#guard decide ((solveSel ι (fun _ => some 7) 2 2 A1 u1).map (Arr.toVec 2) (Arr.toVec 2) =
  (solveArr 2 2 A1 u1).map (Arr.toVec 2) (Arr.toVec 2))
-- **forged witness**: a row too short where the true entry is `1`
#guard !ratWitnessOk ι 1 2 #[#[0, 1]] #[#[0]]
-- a short row is fine where the true entry is `0` (`getD` reads `0`)
#guard ratWitnessOk ι 1 2 #[#[1, 0]] #[#[1]]
-- extra entries beyond the checked `n` columns are ignored, and do not change the answer
#guard ratWitnessOk ι 1 2 #[#[1, 2]] #[#[1, 2, 99]]
#guard decide ((solveArrQ ι 1 2 #[#[1, 2, 99]] (V [x])).map (Arr.toVec 2) (Arr.toVec 1) =
  (solveArr 1 2 #[#[1, 2]] (V [x])).map (Arr.toVec 2) (Arr.toVec 1))
-- negative control for `agree` itself: a different system does not agree
#guard !decide ((solveSel ι toQ 2 2 A1 u1).map (Arr.toVec 2) (Arr.toVec 2) =
  (solveArr 2 2 A1 (V [x, 2])).map (Arr.toVec 2) (Arr.toVec 2))

end Risch.Test.P10cO3
