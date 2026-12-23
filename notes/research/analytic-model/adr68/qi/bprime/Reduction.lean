import Tool.QIRoute
open Risch Risch.Printed Risch.Tool
namespace RedCheck
def valAt (c : ℚ) : DExpr → Option ℚ
  | .x => some c
  | .rat q => some q
  | .add a b => do pure ((← valAt c a) + (← valAt c b))
  | .mul a b => do pure ((← valAt c a) * (← valAt c b))
  | .neg a => do pure (-(← valAt c a))
  | .inv a => do let v ← valAt c a; if v ≠ 0 then some v⁻¹ else none
  | .zpow a k => do let v ← valAt c a; if 0 ≤ k ∨ v ≠ 0 then some (v ^ k) else none
  | .exp a => if valAt c a = some 0 then some 1 else none
  | .log a => if valAt c a = some 1 then some 0 else none
  | .sin a => if valAt c a = some 0 then some 0 else none
  | .cos a => if valAt c a = some 0 then some 1 else none
  | .arctan a => if valAt c a = some 0 then some 0 else none
  | _ => none

/-- **QI-D9 `AdmQAt c`.** Every trigonometric argument has a rational value at `c`, and every arctan argument the
value `0` (arctan of a nonzero rational is irrational). `AdmQ`'s recursion otherwise. -/
def AdmQAt (c : ℚ) : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQAt c a && AdmQAt c b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQAt c a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (valAt c a).isSome && AdmQAt c a
  | .arctan a => AdmQAt c a && valAt c a == some 0
  | _ => false


def readLines (p : String) : IO (List String) := do
  let s ← IO.FS.readFile p
  pure ((s.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter fun l => l != "" && !l.startsWith "#")
#eval show IO Unit from do
  let a ← readLines "/home/claude/scratch/plans/planB/t0.txt"
  let b ← readLines "/home/claude/scratch/plans/planB/parity.txt"
  let ins := (a ++ b).eraseDups
  let mut n := 0; let mut adm := 0; let mut bad : List String := []
  for s in ins do
    match (parseD s).toOption.bind fun (src, _) => ToDExpr.ofSrc "x" src with
    | none => pure ()
    | some e =>
      n := n + 1
      if Risch.Analytic.QI.AdmQ e then
        adm := adm + 1
        if !AdmQAt 0 e then bad := s :: bad
  IO.println s!"inputs {ins.length}; DExpr {n}; AdmQ {adm}; AdmQ but not AdmQAt 0: {bad.length} {bad.take 5}"
end RedCheck
