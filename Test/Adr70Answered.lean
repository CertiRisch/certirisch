import Tool.Run

/-!
# ADR 0070: every answered output has a proof-status line (ADR 0077 B2: one line, which also says where)

(The lead, 2026-12-16, after a certified answer showed neither in the REPL.) For every input of a corpus covering
the answer paths: re-checked `Expr` answers, rewritten displays, compact sums, certified arctangent forms
(`integrateExpr_lineQ`), cosh/sinh, and `notElementary`, the default text, in every mode (one-shot, REPL,
dimmed, ASCII), contains a line starting "Holds" (for an antiderivative) and a proof-status line ("Proved in Lean").

**Negative control:** an outcome built without them still prints both (the renderer supplies them), and the check
catches a text with the lines removed.
-/

open Risch.Tool

namespace Risch.Tool.TestAnswered

def corpus : List String :=
  ["x*exp(x)", "1/(x^2-1)", "1/(x^2+1)", "x/(x^2+2*x+5)", "1/(x^2+x+1)", "(x^2+1)/(x^4+1)", "1/(x^3+1)",
   "1/(x^2-2)", "1/(x^5+x+1)", "1/(x^4+1)", "sinh(x)", "log(x)/x", "1/(x*log(x))", "0", "exp(x^2)", "exp(x)/x",
   "t^2 dt", "(1-x^2+x^3)/(1+x+x^2+x^3)", "1/(x^2+1)^2"]

def lines (t : String) : List String :=
  ((t.replace "\x1b[2m" "").replace "\x1b[22m" "" |>.splitOn "\n").map (·.trimAscii.toString)

/-- The text has its proof-status line, which says where the answer holds (ADR 0077 B2, rule 14: the lead's
templates, "Proved in Lean …" or, for existence only, "An elementary antiderivative is proved in Lean …"; was a
"Holds" line and a "Proved in Lean" line). -/
def complete (o : Outcome) (t : String) : Bool :=
  let ls := lines (Display.asciiText t)
  ls.any (·.startsWith "Proved in Lean") ||
    (o.verdict == "integral" && ls.any (·.startsWith "An elementary antiderivative is proved in Lean"))

def modes (o : Outcome) : List String :=
  [o.toText, o.toText (repl := true), o.toText (dim := true), o.toText .ascii, o.toText .ascii (repl := true)]

#guard corpus.all fun s =>
  let o := run s
  !(o.verdict == "integral" || o.verdict == "notElementary") || (modes o).all (complete o)

-- control: an outcome that lost its lines still prints them, and the check catches their absence
def bare : Outcome := { run "1/(x^2+1)" with holds := "", notes := [] }
#guard (modes bare).all (complete bare)
#guard !complete (run "1/(x^2+1)") "∫ 1/(x² + 1) dx = arctan(x) + C\n"

end Risch.Tool.TestAnswered
