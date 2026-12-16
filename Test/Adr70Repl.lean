import Tool.Repl

/-!
# ADR 0070 U2r: the REPL, as scripted sessions

`Repl.session` feeds lines to `Repl.step` (the loop's pure part; the terminal side is `Tool/Main.lean` and
`Tool/LineEdit.lean`): each command, `!n` and `!!`, a malformed line followed by a good one, the ASCII prompt, and
the end of a session at `:quit`. `:as ascii` re-reads to the run's own antiderivative on every answered input
of a corpus (amendment 3's round-trip requirement for the checked form).

**Negative controls** (rule 9):
- `!n` out of range, `!x`, and `!!` before any input give a message and run nothing;
- an unknown command runs nothing (and is not read as an integrand);
- the `:as ascii` re-read check rejects the display form `log|u|` (the parser has no `|`), and a near-miss
  antiderivative re-reads to a different expression;
- lines after `:quit` are not run.
-/

open Risch.Tool Risch.Tool.Repl Risch.Build

namespace Risch.Tool.TestRepl

def has (s t : String) : Bool := (s.splitOn t).length > 1
def count (s t : String) : Nat := (s.splitOn t).length - 1

-- an integrand, then the commands
#guard has (session ["x*exp(x)"]) "∫ x·exp(x) dx = (x − 1)·exp(x) + C"
#guard has (session [":help"]) ":tutorial"
#guard has (session [":help"]) "Reserved: e (Euler's number"
#guard has (session [":details", "x*exp(x)"]) "Expert view on."
#guard has (session [":details", "x*exp(x)"]) "Risch.Build.integrateExpr_sound"
#guard has (session [":details", ":details", "x*exp(x)"]) "Expert view off."
#guard !has (session [":details", ":details", "x*exp(x)"]) "Risch.Build.integrateExpr_sound"
#guard has (session [":json", "x*exp(x)"]) "\"verdict\": \"integral\""
#guard has (session [":about"]) "What \"decides\" means"
#guard (step {} ":about").2.logo   -- :about shows the full logo (the terminal side draws it)
#guard !(step {} ":help").2.logo
#guard has (session [":version"]) "CertiRisch"
#guard ((step {} ":tutorial").2.tutorial)
#guard ((step {} ":quit").2.quit) && ((step {} ":q").2.quit)
-- lines after :quit are not run (control)
#guard !has (session [":quit", "x*exp(x)"]) "exp"

-- history and !n
#guard session ["x*exp(x)", "1/x", ":history"] |>.endsWith "1  x*exp(x)\n2  1/x\n"
#guard has (session ["x*exp(x)", "1/x", "!1"]) "∫ x*exp(x)\nRead as:"
#guard count (session ["x*exp(x)", "1/x", "!1"]) "(x − 1)·exp(x) + C" == 2
#guard count (session ["1/x", "!!"]) "log|x| + C" == 2
#guard (step (step {} "1/x").1 "!!").1.history.size == 2
-- controls: nothing runs
#guard session ["!3"] == "There is no input number 3; :history lists them.\n"
#guard session ["!!"] == "There is no earlier input yet.\n"
#guard has (session ["!x"]) "After ! write a number"
#guard session [":history"] == "No inputs yet.\n"

-- a malformed line, then a good one: the loop goes on
#guard has (session ["x +* 2", "x*exp(x)"]) "I could not read that"
#guard has (session ["x +* 2", "x*exp(x)"]) "(x − 1)·exp(x) + C"
-- an unknown command, with a suggestion, is not run as an integrand (control)
#guard session [":detials"] == "Unknown command :detials. Did you mean :details? :help lists the commands.\n"
#guard (step {} ":foo").1.history.size == 0
-- formats not yet available say so
#guard has (session [":as latex"]) "comes in a later version"

-- the ASCII prompt and the fallback
#guard prompt .ascii == "int> " && prompt .unicode == "∫ "
#guard has (session ["1/(x^2-1)"] { style := .ascii }) "int 1/(x^2 - 1) dx = (1/2)*log|x - 1| - (1/2)*log|x + 1| + C"
#guard (session ["1/(x^2-1)", ":help"] { style := .ascii }).toList.all (·.val < 128)

-- :as ascii: the checked form, with its note
#guard has (session ["1/(x^2-1)", ":as ascii"]) "(1/2)*log(x - 1) - (1/2)*log(x + 1)\nNote: log(u) is the form"
#guard session [":as ascii"] == "There is no answer yet: type an integrand first.\n"
#guard has (session ["exp(x^2)", ":as ascii"]) "no antiderivative to print"

/-- `:as ascii`'s text re-read by the parser (in the run's variable) gives the run's own antiderivative. -/
def rereads (o : Outcome) (txt : String) : Bool :=
  match o.answerExpr, analyze s!"{txt} d{o.var}" with
  | some g, .ok i => i.lowered.expr == g && i.lowered.obligations.isEmpty
  | _, _ => false

def corpus : List String :=
  ["x*exp(x)", "1/(x^2 - 1)", "log(x)", "log(x)/x", "1/(x*log(x))", "exp(x)/(1 + exp(x))", "x^2*exp(x)",
   "t^2 dt", "1/x", "x^3 - 2*x + 5", "1/(x^3 - x)", "exp(2*x)*x", "log(x)^2", "x*log(x)", "exp(exp(x))*exp(x)",
   "1/(x^2 + 2*x + 1)", "(x + 1)/(x^2 + 1)*0 + 1/(x - 3)", "exp(x)*log(x) + exp(x)/x", "sinh(x)", "cosh(x)^2",
   "y*exp(y) dy", "u/(u^2 - 4) du", "2x e^x", "x**3*exp(x**2)"]

def answered : List Outcome := (corpus.map run).filter fun o => o.verdict == "integral" && o.asciiForm.isSome

#guard answered.length ≥ 20
#guard answered.all fun o => rereads o (o.asciiForm.getD "")
-- controls: the display form (with |u|) does not re-read, and a near miss re-reads to something else
#guard !(rereads (run "1/(x^2 - 1)") ((run "1/(x^2 - 1)").display.getD ""))
#guard !(rereads (run "x*exp(x)") "x*exp(x)")
#guard !(rereads (run "1/x") "")

end Risch.Tool.TestRepl
