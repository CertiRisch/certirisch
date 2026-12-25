import Tool.Run
import Tool.Tutorial

/-!
# ADR 0070 §24.3: the parse–print round trip at run time (approved §24.6)

Every answer and every echo is checked by `Tool/RoundTrip.lean` before it is shown (`Risch.Tool.roundTrip`, in `run`):
the exact form reads back to the same tree, the display agrees with it numerically and reads back from Unicode, and
the echo reads back. Checked here on the tutorial's inputs and on typical answers (none falls back to the exact
form). **Negative controls (the lead's two):** a printer that drops the parentheses of a difference
(`a − (b − c)` → `a − b − c`), and one that folds `-(2)` into `-2`, are caught; each mutation is shown to change the
printed text first, so the controls are not vacuous.
-/

open Risch.Tool Risch.Build

namespace Risch.Tool.TestRoundTrip

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

/-! ## Every answer and echo passes -/

def inputs : List String :=
  (Tutorial.examples.toList.map (·.input)) ++
  ["x*exp(x)", "1/(x^2-1)", "log(x)/x", "x^2*exp(-x)", "1/(1+exp(x))", "x*log(x^2+1)", "cosh(x)^2", "tanh(x)",
   "1/(x^3-1)", "(x^2+1)/(x^2-1)", "exp(x)/(exp(2*x)+1)", "x^n", "exp(a*x)", "1/(a*x+b)", "1/(x^2+a^2)"]

#guard inputs.all fun s => !has ((r s).toText) Explain.roundTripFailed
-- including an answer in another variable (`t^2 dt`: the display and the exact form both in t)
-- (rule 14, 2026-12-24: the one display rule writes a factor after a bracketed fraction without ·; was "(1/3)·t³" style)
#guard has (r "t^2 dt").toText "∫ t² dt = (1/3)t³ + C"
#guard inputs.all RoundTrip.echoOk
-- the U1 answers among them: the exact form reads back to the same tree
#guard inputs.all fun s => match (r s).answerExpr with
  | some G => RoundTrip.exactOk printExpr G
  | none => true

-- found by this check (U5's exact form): a division by a parameter keeps its call's parentheses (`inv(a)`, not `inva`)
#guard (r "exp(a*x)").answer == some "inv(a)*exp(a*x)"
#guard (r "exp(a*x)").display == some "exp(a*x)/a"

/-! ## Negative controls: mutated printers are caught -/

/-- `a − (b − c)`: `x − (x − 2)`. -/
def diffOfDiff : Expr := .add (.exp .x) (.neg (.add .x (.neg (.rat 2))))
/-- `-(2)·x`: a negated literal, kept as a tree `neg (rat 2)`. -/
def negLit : Expr := .add .x (.mul (.neg (.rat 2)) (.exp .x))

/-- Drops the parentheses of a subtracted difference (`- (b - c)` → `- b - c`). -/
def dropParens (e : Expr) : String :=
  let s := printExpr e
  match s.splitOn " - (" with
  | [a, b] =>
    match b.splitOn ")" with
    | inner :: rest => if has inner " - " then a ++ " - " ++ inner ++ ")".intercalate rest else s
    | [] => s
  | _ => s

/-- Folds `-(2)` into `-2`. -/
def foldNeg (e : Expr) : String := (printExpr e).replace "-(2)" "-2"

-- the honest printer passes on both
#guard RoundTrip.exactOk printExpr diffOfDiff && RoundTrip.exactOk printExpr negLit
-- each mutation changes the printed text (non-vacuous) ...
#guard dropParens diffOfDiff != printExpr diffOfDiff
#guard foldNeg negLit != printExpr negLit
-- ... and is caught
#guard !RoundTrip.exactOk dropParens diffOfDiff
#guard !RoundTrip.exactOk foldNeg negLit
-- a display that is not the exact form's value is caught too (a dropped minus sign)
#guard RoundTrip.displayOk "(x - 1)*exp(x)" "(x - 1)*exp(x)"
#guard !RoundTrip.displayOk "(x + 1)*exp(x)" "(x - 1)*exp(x)"

end Risch.Tool.TestRoundTrip
