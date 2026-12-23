import Tool.Syntax
import Risch
/-!
# ADR 0076 option (a) draft (scratch, PROPOSED, not signed): QI-D8 `val0`, `AdmQ`, and the three amended statements.
-/
set_option autoImplicit false
noncomputable section
namespace Risch.Analytic.QI
open Filter Topology
open Risch Risch.Printed Risch.M2I Risch.Analytic Risch.S2 Risch.S2b
open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b
open scoped Differential

/-- **QI-D8 (proposed).** The value at `0` of a real-analytic-everywhere argument, when it is decided rational by
syntax: `x`, rationals and inverses of nonzero rationals, `+ × −`, nonnegative powers, and `exp`, `sin`, `cos` of arguments whose value at 0 is `0`.
`none` otherwise (a sufficient test only). -/
def val0 : DExpr → Option ℚ
  | .x => some 0
  | .rat q => some q
  | .add a b => do pure ((← val0 a) + (← val0 b))
  | .mul a b => do pure ((← val0 a) * (← val0 b))
  | .neg a => do pure (-(← val0 a))
  | .inv (.rat q) => if q ≠ 0 then some q⁻¹ else none
  | .zpow a k => if 0 ≤ k then do pure ((← val0 a) ^ k.toNat) else none
  | .exp a => if val0 a = some 0 then some 1 else none
  | .sin a => if val0 a = some 0 then some 0 else none
  | .cos a => if val0 a = some 0 then some 1 else none
  | _ => none

/-- **QI-D8 (proposed).** A3b's admissibility, decided by syntax: every trigonometric argument has a rational value at
`0` by `val0` (so it is entire on `ℝ` with a rational value at 0, and its germ `±ι·a` is in `cS s` at every `s`). -/
def AdmQ : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQ a && AdmQ b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQ a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (val0 a).isSome && AdmQ a
  | _ => false

end Risch.Analytic.QI
end
namespace S1
open Risch Risch.Tool Risch.Printed Risch.M2I Risch.Analytic.QI Risch.S2b Risch.S2

partial def toD : Src → Except String DExpr
  | .num s => match Risch.Build.parseNum s with
    | some q => pure (.rat q) | none => throw s!"num {s}"
  | .ident "x" => pure .x
  | .ident "e" => pure (.exp (.rat 1))
  | .ident s => throw s!"ident {s}"
  | .add a b => return .add (← toD a) (← toD b)
  | .sub a b => return .add (← toD a) (.neg (← toD b))
  | .mul a b => return .mul (← toD a) (← toD b)
  | .div a b => return .mul (← toD a) (.inv (← toD b))
  | .neg a => return .neg (← toD a)
  | .paren a => toD a
  | .pow (.ident "e") b => return .exp (← toD b)
  | .pow a b => do
    let a' ← toD a
    match ← toD b with
    | .rat q => if q.den == 1 then pure (.zpow a' q.num) else throw "rational power"
    | .neg (.rat q) => if q.den == 1 then pure (.zpow a' (-q.num)) else throw "rational power"
    | _ => throw "symbolic power"
  | .app f a => do
    let a' ← toD a
    match f with
    | "exp" => pure (.exp a') | "log" | "ln" => pure (.log a')
    | "sin" => pure (.sin a') | "cos" => pure (.cos a') | "tan" => pure (.tan a')
    | "cot" => pure (.cot a') | "sec" => pure (.sec a') | "csc" => pure (.csc a')
    | g => throw s!"fn {g}"
  | .call g _ => throw s!"call {g}"
end S1
def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.readFile args[0]!).splitOn "\n"
  for a in ls do
    match a.splitOn "\t" with
    | [id, s] =>
      match Risch.Tool.parse s with
      | .error _ => IO.println s!"{id}\tparse"
      | .ok src => match S1.toD src with
        | .error _ => IO.println s!"{id}\ttoD"
        | .ok e => IO.println s!"{id}\t{Risch.Analytic.QI.InQI e}\t{Risch.Analytic.QI.AdmQ e}"
    | _ => pure ()
  return 0
