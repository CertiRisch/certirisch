import Risch

/-! One control of `Test/StructureCheck.lean` (ADR 0006), in its own file because it takes ~210 s
interpreted: an irregular step below a regular one: the witness is lifted, it is a constant, and it
is not rational. The definitions are copied verbatim from `Test/StructureCheck.lean`. -/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

namespace Risch.Adr6Test

open Risch

def kindC {n : ℕ} {T : Tower n} : TowerCheck T → String
  | .regular => "regular"
  | .relation _ => "relation"
  | .failed => "failed"

/-- The witness, as the new constant itself. -/
def relA {n : ℕ} {T : Tower n} : TowerCheck T → Option (Lvl n)
  | .relation w => some w.a
  | _ => none

/-- Is the witness a constant? Decides `T.D a = 0` at the witness's own level. -/
def relConst {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => decide (T.D w.a = 0)
  | _ => false

/-- Is `a` outside `ℚ`? `a ∈ ℚ` iff `a ∈ span_ℚ{1}` (S5). -/
def notRat {n : ℕ} (a : Lvl n) : Bool := (spanQ ![(1 : Lvl n)] a).isNone

/-- Is the witness not rational? -/
def relNotRat {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => notRat w.a
  | _ => false

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def B : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
theorem hx : x ≠ 0 := Lvl.x_ne_zero 0
def X : Lvl 1 := Lvl.up x
def t1 : Lvl 1 := Lvl.t 0
theorem X_ne : X ≠ 0 := (map_ne_zero _).mpr hx

def TL : Tower 1 := B.snoc (.log x hx)          -- ℚ(x)(log x)
def T_logx2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
def T_lift : Tower 3 := T_logx2.snoc (.exp (Lvl.up (Lvl.up x)))
#guard relConst (checkTower T_lift) && relNotRat (checkTower T_lift)

end Risch.Adr6Test
