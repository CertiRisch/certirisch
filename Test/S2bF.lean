import Risch.S2b.OfQSound
import Risch.S2b.Ops
import Risch.ParamFront.Sound
import Risch.Const.CheckSpanK
import Risch.TB.Instance

/-!
# ADR 0051 (S2b), stage S2b-F: Part B's tests

Moved from the signed-off draft (`notes/decisions/0051-draft/v3.4/`, `TestsB_body.lean` and
`TestsC_body.lean`): the run's checks on `stepExpK` over `FQ 0` with stub components (stand-ins,
checklist item 6: the components are `dyn`'s at S2b-E), routing conservativity (item 11), the mixed
tower (H-1), and B-S5 against today's `risch` on `ℚ` towers (H-2).
-/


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


/-! # ADR 0051 v2, Part C tests: routing conservativity (item 11), the mixed tower (H-1), B-S5 on
`ℚ` (H-2), `integrateE` through the interface with stub parameters (M-1), route (a) (H-3) -/

namespace Risch.S2b.TestsC
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF

abbrev F1 := FQ 0
def c0 : F1 := FQ.fvar 0 0
def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def xK : LvlK F1 0 := LvlK.x 0
def cK (c : F1) : LvlK F1 0 := LvlK.cst 0 c
def up (a : LvlK F1 0) : LvlK F1 1 := Frac.C a

/-! ## Routing conservativity (item 11; v1's, with `PD`) -/

/-- `PD` with stub exp components (stand-in, item 6) -/
def PE : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .err, rdeE := fun _ _ _ _ => .err }
def TL : TowerK F1 1 := TowerK.base.snoc (.log xK (by decide))
def t1 : LvlK F1 1 := LvlK.t 0
def x1 : LvlK F1 1 := LvlK.x 1
#guard kd (rischK₀E PE checkTowerS TowerK.base (cK c0 * xK)) == kd (rischK₀ PD checkTowerS TowerK.base (cK c0 * xK))
#guard kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK - cK c0))) == "integral"
#guard kd (rischK₀E PE checkTowerS TL t1) == kd (rischK₀ PD checkTowerS TL t1)
#guard kd (rischK₀E PE checkTowerS TL t1) == "integral"
#guard kd (rischK₀E PE checkTowerS TL (1 / t1)) == kd (rischK₀ PD checkTowerS TL (1 / t1))
#guard kd (rischK₀E PE checkTowerS TL (1 / t1)) == "notElementary"
#guard kd (rischK₀E PE checkTowerS TL (up (cK c0 / xK) / t1)) == "integral"
#guard kd (rischK₀E PE checkTowerS TL (1 / x1)) == "integral"
def TE : TowerK F1 1 := TowerK.base.snoc (.exp xK)
#guard kd (rischK₀ PD checkTowerS TE (LvlK.t 0)) == "unknown"
#guard kd (rischK₀E PE checkTowerS TE (LvlK.t 0)) == "unknown"

/-! ## End-to-end exp paths (stand-in components) -/

def PEs : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .ok 0 [] [], rdeE := fun _ _ fc g => .sol (g / fc) }
def PEn : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .ok 0 [] [], rdeE := fun _ _ _ _ => .no }
#guard kd (rischK₀E PEs checkTowerS TE (LvlK.t 0)) == "integral"
def TEc : TowerK F1 1 := TowerK.base.snoc (.exp (cK c0 * xK))
#guard kd (rischK₀E PEs checkTowerS TEc (up (cK c0) * (LvlK.t 0 : LvlK F1 1))) == "integral"
def TE2 : TowerK F1 1 := TowerK.base.snoc (.exp (xK * xK))
#guard kd (rischK₀E PEs checkTowerS TE2 (LvlK.t 0)) == "unknown"
#guard kd (rischK₀E PEn checkTowerS TE2 (LvlK.t 0)) == "notElementary"

/-! ## H-1: the mixed tower `x, eˣ, log x` (review CE1) -/

/-- `x, eˣ, log x`: a log step above an exp step -/
def TX1 : TowerK F1 1 := TowerK.base.snoc (.exp xK)
def TX2 : TowerK F1 2 := TX1.snoc (.log (LvlK.x 1) (LvlK.x_ne_zero 1))
def lg : LvlK F1 2 := LvlK.t 1
def ex : LvlK F1 2 := Frac.C (LvlK.t 0)
#guard (match checkTowerS TX2 with | .regular => true | _ => false)
-- the defect (v1, CE1): with `PD`'s LI the log level above the exp level fails: `∫ log x` unknown
#guard kd (rischK₀E PEs checkTowerS TX2 lg) == "unknown"

/-- A stand-in for `liNonLogK` (item 6): on a non-log level, a question whose data lie in the level
below is answered there by the stand-in recursively (`PD.LI` at log towers), lifted; else `fail`. -/
def liStub : {n : ℕ} → (T : TowerK F1 n) → LvlK F1 n → LvlK F1 n → LIAnswer (LvlK F1 n)
  | 0, .base, lc, w => (PD : RunParamsK F1).LI .base lc w
  | _, .snoc T s, lc, w =>
    if logTowerB (T.snoc s) then (PD : RunParamsK F1).LI (T.snoc s) lc w else
    if lc.1.num.natDegree = 0 ∧ lc.1.den.natDegree = 0 ∧ w.1.num.natDegree = 0 ∧
        w.1.den.natDegree = 0 then
      match liStub T (lc.1.num.coeff 0 / lc.1.den.coeff 0) (w.1.num.coeff 0 / w.1.den.coeff 0) with
      | .sol b c => .sol (Frac.C b) (Frac.C c)
      | .no => .no
      | .fail => .fail
    else .fail
def PEm : RunParamsE F1 := { PEs with LI := liStub }
-- with the exp-level case (stand-in): `∫ log x`, `∫ (eˣ + log x)`, `∫ 1/log x`, `∫ eˣ·log x`... on `TX2`
#guard kd (rischK₀E PEm checkTowerS TX2 lg) == "integral"
#guard kd (rischK₀E PEm checkTowerS TX2 (ex + lg)) == "integral"
#guard kd (rischK₀E PEm checkTowerS TX2 (1 / lg)) == "notElementary"
-- control: on the log tower the stand-in is `PD.LI`
#guard kd (rischK₀E PEm checkTowerS TL t1) == "integral"

/-! ## H-2: B-S5, the concrete `RunParamsE.ofQ` against today's `risch` (ℚ towers) -/

def qx : Lvl 0 := LvlK.x 0
def QE : Tower 1 := Tower.base.snoc (.exp qx)
def QX : Tower 2 := QE.snoc (.log (LvlK.x 1) (LvlK.x_ne_zero 1))
def QE2 : Tower 1 := Tower.base.snoc (.exp (qx * qx))
def same {n : ℕ} (T : Tower n) (f : Lvl n) : Bool :=
  kindK (rischK₀E RunParamsE.ofQ checkQ T f) == kindQ (risch T f)
def kq {n : ℕ} (T : Tower n) (f : Lvl n) : String := kindK (rischK₀E RunParamsE.ofQ checkQ T f)
#guard same QE (LvlK.t 0) && kq QE (LvlK.t 0) == "integral"
def qxe : Lvl 1 := LvlK.up qx * LvlK.t 0
#guard same QE qxe && kq QE qxe == "integral"
#guard same QE2 (LvlK.t 0) && kq QE2 (LvlK.t 0) == "notElementary"
#guard same QX (LvlK.t 1) && kq QX (LvlK.t 1) == "integral"
#guard same QX (1 / LvlK.t 1) && kq QX (1 / LvlK.t 1) == "notElementary"
-- a log part at the exp level: ∫ eˣ/(eˣ + 1) = log(eˣ + 1), ∫ 1/(eˣ + 1) = x − log(eˣ + 1)
def qlg : Lvl 1 := LvlK.t 0 / (LvlK.t 0 + 1)
def qlg2 : Lvl 1 := 1 / (LvlK.t 0 + 1)
#guard same QE qlg && kq QE qlg == "integral"
#guard same QE qlg2 && kq QE qlg2 == "integral"
def qel : Lvl 2 := LvlK.up (LvlK.t 0) + LvlK.t 1
#guard same QX qel && kq QX qel == "integral"

end Risch.S2b.TestsC
