import Risch.AlgC.M1.PrinOf
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054 stage M1e: `prinOf` (M1-D13) on the run's `fibreOfN` supports

Guards (rule R2; amendment D's sanity cases (B)–(C) with the run's `fibreOfN` in place of the
review's hand-extended witnesses), on `y² = x³ + 1` over `x = 2` (`y = ±3`). Also the tests of the
mutation spec `notes/decisions/0054-mutants-m1e.json`.
- (B) `a = (x − 2)⁻³`, (C) `a = (x − 2)³`: `precP` and `prinOf` fail at precision 2–3 and pass at
  4–5, and every answer passes `checkPrinP` (the self-check, M1-S11's first conjunct).
- `3P₊ − 3P₋` is principal (order 3 in the Jacobian), `prinOf` answers; `P₊ − P₋` is not (an honest
  `none` with `precP` true: M1-S11's second conjunct read backwards); `D = 0` answers.
-/

namespace Risch.AlgC.M1.T54P
open CompPoly Risch.GC Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs
def C3 : Curve := ⟨2, [q [-1, 0, 0, -1], 0]⟩

def sN (N : ℕ) : WSupp := ⟨[fibreOfN factorSystemNF C3 (q [-2, 1]) N], fibreInfOf C3⟩

/-- `prinOf`'s answer passes the self-check, or is `none`. -/
def answers (s : WSupp) (mD : Mults) : Option Bool :=
  (prinOf C3 s mD).map fun pc => checkPrinP C3 s mD (Mults.zeroOn s) pc

#guard (List.range 4).all fun i => checkSuppP C3 (sN (i + 2))
-- (B) `a = (x − 2)⁻³`: `D = −3P₋ − 3P₊ + 6∞`
#guard [2, 3, 4, 5].map (fun N => precP C3 (sN N) ⟨[[-3, -3]], [6]⟩) == [false, false, true, true]
#guard [2, 3, 4, 5].map (fun N => answers (sN N) ⟨[[-3, -3]], [6]⟩) == [none, none, some true, some true]
-- (C) `a = (x − 2)³`: `D = 3P₋ + 3P₊ − 6∞`
#guard [2, 3, 4, 5].map (fun N => precP C3 (sN N) ⟨[[3, 3]], [-6]⟩) == [false, false, true, true]
#guard [2, 3, 4, 5].map (fun N => answers (sN N) ⟨[[3, 3]], [-6]⟩) == [none, none, some true, some true]
-- principal and not: `3P₊ − 3P₋` (order 3 in the Jacobian), `P₊ − P₋`, and `D = 0`
#guard precP C3 (sN 8) ⟨[[3, -3]], [0]⟩ && answers (sN 8) ⟨[[3, -3]], [0]⟩ == some true
#guard precP C3 (sN 8) ⟨[[1, -1]], [0]⟩ && answers (sN 8) ⟨[[1, -1]], [0]⟩ == none
#guard answers (sN 2) ⟨[[0, 0]], [0]⟩ == some true
-- the certificates' clearing exponents (`δ = (x − 2)^A`)
#guard ((prinOf C3 (sN 4) ⟨[[-3, -3]], [6]⟩).map fun pc => (pc.aexp, pc.aexp')) == some ([3], [0])
#guard ((prinOf C3 (sN 4) ⟨[[3, 3]], [-6]⟩).map fun pc => (pc.aexp, pc.aexp')) == some ([0], [3])

/-! ### The bounds are exact (amendment D, L-2 (a)): the kernel is `ℚ·(a·δ)` for principal `D` -/

/-- The dimension of `prinOf`'s kernel (its system, rebuilt from the producer's definitions). -/
def kerDim (C : Curve) (s : WSupp) (mD : Mults) : ℕ :=
  let n := C.n
  let m := ((superF C).getD 0).natDegree
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let δ := piPow (s.fins.map (·.π)) aexp
  let us := unknowns n m δ.natDegree (mD.inf.getD 0 0)
  let rows := (condAll C s mD ((List.range n).map fun _ => 0)).length
  let cols : List (List ℚ) := us.map fun c => condAll C s mD (monoU n c.1 c.2)
  (Risch.Linear.kernelF rows us.length fun r c => (cols.getD c []).getD r 0).length

#guard [kerDim C3 (sN 4) ⟨[[-3, -3]], [6]⟩, kerDim C3 (sN 4) ⟨[[3, 3]], [-6]⟩,
  kerDim C3 (sN 8) ⟨[[3, -3]], [0]⟩, kerDim C3 (sN 2) ⟨[[0, 0]], [0]⟩] == [1, 1, 1, 1]
#guard kerDim C3 (sN 8) ⟨[[1, -1]], [0]⟩ == 0

/-! ### A ramified place with an odd multiplicity: `a = 1/y` on the branch fibres -/

/-- The fibres over `x + 1` and `x² − x + 1` (where `y = 0`, `e = 2`). -/
def sB (N : ℕ) : WSupp := ⟨[fibreOfN factorSystemNF C3 (q [1, 1]) N,
  fibreOfN factorSystemNF C3 (q [1, -1, 1]) N], fibreInfOf C3⟩

#guard (sB 8).fins.map (fun f => f.places.map (·.e)) == [[2], [2]]
#guard checkSuppP C3 (sB 8)
-- `div(1/y) = −P₋₁ − Q + 3∞`: `A = 1`, `e·A + d = 1` condition at each branch place
#guard precP C3 (sB 8) ⟨[[-1], [-1]], [3]⟩ && answers (sB 8) ⟨[[-1], [-1]], [3]⟩ == some true
#guard kerDim C3 (sB 8) ⟨[[-1], [-1]], [3]⟩ == 1
-- `div(y) = P₋₁ + Q − 3∞`
#guard answers (sB 8) ⟨[[1], [1]], [-3]⟩ == some true

end Risch.AlgC.M1.T54P
