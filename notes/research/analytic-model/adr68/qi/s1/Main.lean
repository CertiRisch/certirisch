import QIRun
import Tool.Syntax
-- scratch (S1, measure only; untrusted harness): the tool's parser (Tool.Syntax.parse), a syntax-only transcription
-- Src → DExpr (no rewriting), then the library's `InQI`/`lowerQ` (ADR 0076 Q1) and the draft's `runQ` over ℚ(i).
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

def kd {n : ℕ} {T : TowerK KI n} {f : LvlK KI n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def kindQ : QResult KI → String
  | .ran _ _ _ _ r => kd r
  | .refused .notInFragment => "notInFragment"
  | .refused .buildFailed => "buildFailed"
  | .refused (.report r) => match r with
    | .undefined => "undefined" | .logConst .. => "logConst" | .expConst .. => "expConst"
    | .expRoot .. => "expRoot" | .logRoot .. => "logRoot"
def none' : ExprK KI → RebaseW KI := fun _ => ⟨[], []⟩
end S1

open S1 in
def main (args : List String) : IO UInt32 := do
  let [id, s] := args | return 2
  match Risch.Tool.parse s with
  | .error m => IO.println s!"\{\"id\":\"{id}\",\"stage\":\"parse\",\"msg\":\"{m}\"}"
  | .ok src =>
    match toD src with
    | .error m => IO.println s!"\{\"id\":\"{id}\",\"stage\":\"toD\",\"msg\":\"{m}\"}"
    | .ok e =>
      let inq := Risch.Analytic.QI.InQI e
      let t0 ← IO.monoMsNow
      let r ← IO.lazyPure fun _ => kindQ (Risch.Analytic.QI.runQ Risch.Analytic.QI.PE Risch.Analytic.QI.ιI none' e)
      let t1 ← IO.monoMsNow
      IO.println s!"\{\"id\":\"{id}\",\"stage\":\"ran\",\"inQI\":{inq},\"result\":\"{r}\",\"ms\":{t1-t0}}"
  return 0
