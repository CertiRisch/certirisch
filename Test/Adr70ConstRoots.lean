import Tool.Run

/-!
# Constant radicands, messages in the input's terms, the web pages' examples (the lead, 2026-12-19)

1. **Constant radicands are evaluated before any reading** (`Syntax.foldConst`): `√0 = 0`, `x·√0 = 0`, `0^(1/3) = 0`,
   `(1 − 1)^(1/2) = 0` (antiderivative `C`), `√4 = 2`, `8^(1/3) = 2`, `(9/4)^(1/2) = 3/2`; "Read as" still shows the input
   as typed. Other constant roots are refused in the input's terms (`√3`, `(−8)^(1/3)`, `√(−4)`, `0^(−1/2)`).
2. **No message shows an internal rewrite** (such as `log(0)` for `√0`): a scan over inputs that are refused, with
   negative controls (a message quoting `log(0)` for an input without `log` is flagged).
3. **The web front** (`toResult "web"`): a refusal carries the example inputs (`refusal.inputs`, buttons on the page) and
   no shell commands; the command line keeps its `certirisch '…'` line (control).
-/

open Risch.Tool

namespace Risch.Tool.TestConstRoots

def res (s : String) (front : String := "cli") : Result := (run s).toResult front
def rhs (s : String) : String := (res s).headline.rhs
def anti (s : String) : Option String := (res s).antiderivative.map (·.text)
-- (ADR 0077 B2, rule 14: a refusal's reason is the statement's second line, "… This doesn't tell you whether an
-- elementary formula exists."; it was the refusal message)
def msg (s : String) : String := ((res s).notes.head?).getD ""

-- 1. evaluated constant radicands (the antiderivative of 0 is C)
#guard rhs "sqrt(0)" == "C" && rhs "x*sqrt(0)" == "C" && rhs "0^(1/3)" == "C" && rhs "(1-1)^(1/2)" == "C"
#guard anti "sqrt(4)" == some "2*x"
#guard anti "8^(1/3)" == some "2*x"
#guard anti "(9/4)^(1/2)" == some "(3/2)*x"
#guard anti "x*4^(1/2)" == some "x^2"
-- "Read as" is the input as typed, not the evaluated form
#guard (res "sqrt(0)").read_formula == some "sqrt(0)"
#guard (res "x*4^(1/2)").read_formula == some "x*4^(1/2)"
-- other constant roots: refused, named as typed (Unicode), no internal log
#guard (msg "sqrt(3)").startsWith "√3 is a root of a number that is not an exact power"
#guard (msg "(-8)^(1/3)").startsWith "(−8)^(1/3) is a root of a negative number"
#guard (msg "sqrt(-4)").startsWith "√(−4) is a root of a negative number"
#guard (msg "0^(-1/2)").startsWith "0^(−1/2) is a negative power of 0"
-- a non-constant radicand that is 0 everywhere: named as typed
#guard (msg "(x-x)^(1/2)") == "The integrand is undefined for every x: √(x − x) is not defined at any point. " ++
  "This doesn't tell you whether an elementary formula exists."

-- 2. the scan: no internal forms in what a refused input prints
/-- Words that show an internal rewrite, unless the input itself has them. -/
def leaks (input text : String) : List String :=
  let has (w : String) := (input.splitOn w).length > 1
  ((if has "log" || has "ln" then [] else ["log("]) ++ (if has "exp" || has "e^" || has "e*" then [] else ["exp("]) ++
    ["θ", "Lvl", "FQ", "κ", "t1", "logOdd", "ExprK", "QI"]).filter fun w => (text.splitOn w).length > 1

/-- What the tool says about the input: the headline, the refusal's message and the notes (not the examples line,
whose inputs mention exp and log by design). -/
def clean (s : String) : Bool :=
  let r := res s
  leaks s (" ".intercalate ([r.headline.sentence, r.headline.lhs, (r.refusal.map Refusal.message).getD ""] ++ r.notes)) == []

def scanInputs : List String :=
  ["sqrt(0)", "x*sqrt(0)", "0^(1/3)", "(1-1)^(1/2)", "(x-x)^(1/2)", "0^(-1/2)", "sqrt(3)", "(-8)^(1/3)", "sqrt(-4)",
   "x*sqrt(3)*c", "1/(x-x)", "x^(1/2)/(x^(1/2)-x^(1/2))", "1/sin(x-x)", "sinh(x)/sinh(x-x)", "2^x", "x^x", "e*x",
   "exp(2)*x", "pi*x", "foo(x)", "sqrt(sqrt(x)+1)", "(x^2)^(1/2)"]

#guard scanInputs.all clean
-- controls: a message quoting log(0) for an input without log is flagged; with log in the input it is not
#guard leaks "sqrt(0)" "The integrand is undefined for every x: log(0) divides by 0" == ["log("]
#guard leaks "log(0)" "log(0) is undefined" == []
#guard leaks "x" "t1 = exp(x)" == ["exp(", "t1"]

-- 3. the web front's examples
#guard ((res "sqrt(3)" "web").refusal.map Refusal.inputs) == some (some ["x*exp(x)", "exp(x^2)", "1/(x^2 - 1)", "log(x)/x"])
#guard ((res "sqrt(3)" "web").refusal.map Refusal.examples) == some ""
#guard !(((res "sqrt(3)" "web").toText .unicode).splitOn "certirisch '").length > 1
-- control: the command line keeps its shell examples, and no inputs list
#guard (((res "sqrt(3)").toText .unicode).splitOn "certirisch '").length > 1
#guard ((res "sqrt(3)").refusal.map Refusal.inputs) == some none

end Risch.Tool.TestConstRoots
