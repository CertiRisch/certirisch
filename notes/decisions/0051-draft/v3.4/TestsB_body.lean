
/-! # ADR 0051 v1, Part B tests: the run's checks on `stepExpK`, over `FQ 0`, components stubbed
(stand-ins, checklist item 6: the components are `dyn`'s at build) -/

namespace Risch.S2b.TestsB
open Risch Risch.S2 Risch.Run Risch.FF

abbrev F1 := FQ 0
abbrev K := LvlK F1 0
def T0 : TowerK F1 0 := .base
instance : Differential K := ⟨T0.D⟩
def c0 : F1 := FQ.fvar 0 0
def kind : RunResC F1 (Frac K) → String
  | .int .. => "int" | .no => "no" | .internalError => "internalError"
  | .notYetImplemented => "nyi"
def intVal : RunResC F1 (Frac K) → Option (Frac K)
  | .int v _ _ => some v | _ => none
def downOk : K → RunResC F1 K := fun _ => .int 0 [] []
def downNo : K → RunResC F1 K := fun _ => .no
def st0 : ExpResC F1 K := .ok 0 [] []
def t : Frac K := Frac.X
def cK (c : F1) : K := LvlK.cst 0 c
def run (st : ExpResC F1 K) (η₀ : K) (f : Frac K) (rde : K → K → RdeAnsK K)
    (down : K → RunResC F1 K := downOk) : RunResC F1 (Frac K) :=
  stepExpK (LvlK.cst 0) st η₀ f rde down

-- honest inputs: ∫ eˣ = eˣ (Dy + y = 1, y = 1); ∫ e^{2x} (Dy + 2y = 1, y = 1/2)
#guard kind (run st0 1 t fun _ _ => .sol 1) == "int"
#guard intVal (run st0 1 t fun _ _ => .sol 1) == some t
#guard kind (run st0 2 t fun _ _ => .sol (1/2)) == "int"
-- forged witnesses: a wrong `sol` (2, 0) is an internal error, never an answer
#guard kind (run st0 1 t fun _ _ => .sol 2) == "internalError"
#guard kind (run st0 1 t fun _ _ => .sol 0) == "internalError"
-- the component's `no` and `err`
#guard kind (run st0 1 t fun _ _ => .no) == "no"
#guard kind (run st0 1 t fun _ _ => .err) == "internalError"
-- transcendental constants: ∫ c₀·eˣ (y = c₀); a forged `sol` 1; ∫ e^{c₀ x} (Dy + c₀y = 1, y = 1/c₀)
#guard kind (run st0 1 (Frac.C (cK c0) * t) fun _ _ => .sol (cK c0)) == "int"
#guard kind (run st0 1 (Frac.C (cK c0) * t) fun _ _ => .sol 1) == "internalError"
#guard kind (run st0 (cK c0) t fun _ _ => .sol (1 / cK c0)) == "int"
#guard kind (run st0 (cK c0) t fun _ _ => .sol 1) == "internalError"
-- a forged stage: `v₀ = 1/(t+1)` leaves a non-Laurent remainder: internal error, not `no`
#guard kind (run (.ok (1 / (t + 1)) [] []) 1 t fun _ _ => .sol 1) == "internalError"
-- a forged stage that claims a log `1·D(t+1)/(t+1)` the integrand lacks: non-Laurent remainder
#guard kind (run (.ok 0 [((1 : F1), t + 1)] []) 1 t fun _ _ => .sol 1) == "internalError"
-- call shape (item 2): `f = 1 + t` has support {0, 1}; the RDE is asked at `i = 1` only
#guard kind (run st0 1 (1 + t) fun fc _ => if fc = 0 then .err else .sol 1) == "int"
-- Laurent support with a negative degree: `f = t⁻¹` (Dy − y = 1, y = −1)
#guard kind (run st0 1 (1 / t) fun _ _ => .sol (-1)) == "int"
#guard intVal (run st0 1 (1 / t) fun _ _ => .sol (-1)) == some (-(1 / t))
-- a forged root sum (all zero: `R = 0`) fails `rootOkC`: an internal error, not an answer
def rs0 : RootSumC F1 (Frac K) := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
#guard kind (run (.ok 0 [] [rs0]) 1 t fun _ _ => .sol 1) == "internalError"
-- the stage's own answers
#guard kind (run .no 1 t fun _ _ => .sol 1) == "no"
#guard kind (run .err 1 t fun _ _ => .sol 1) == "internalError"
-- a non-constant solution: ∫ x·eˣ = (x − 1)·eˣ (Dy + y = x, y = x − 1); a forged constant one
#guard kind (run st0 1 (Frac.C (LvlK.x 0) * t) fun _ _ => .sol (LvlK.x 0 - 1)) == "int"
#guard kind (run st0 1 (Frac.C (LvlK.x 0) * t) fun _ _ => .sol (LvlK.x 0)) == "internalError"
-- degenerate inputs: `f = 0` asks nothing; `down`'s `no` propagates
#guard kind (run st0 1 0 fun _ _ => .err) == "int"
#guard kind (run st0 1 (1 + t) (fun _ _ => .sol 1) downNo) == "no"
-- degenerate tower: an exp of a constant (`Db = 0`) is no monomial; the tower check refuses it
def tkind {n : ℕ} {T : TowerK F1 n} : TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | .failed => "failed"
#guard tkind (checkTowerS (TowerK.base.snoc (.exp (cK 2)) : TowerK F1 1)) == "relation"
#guard tkind (checkTowerS (TowerK.base.snoc (.exp (cK c0)) : TowerK F1 1)) == "relation"
#guard tkind (checkTowerS (TowerK.base.snoc (.exp (LvlK.x 0)) : TowerK F1 1)) == "regular"
#guard tkind (checkTowerS (TowerK.base.snoc (.exp (cK c0 * LvlK.x 0)) : TowerK F1 1)) == "regular"

end Risch.S2b.TestsB
