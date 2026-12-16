import Tool.Run

/-!
# ADR 0070 U1: the tool's runs on `integrateExpr`

Each guard runs `Risch.Tool.run` (the tool's whole path: parse, lower, `integrateExpr`, print, closure check)
on an ordinary-notation input, and pins the verdict, the default answer text, the closure check, and the
explanation lines (§9.1: a run that shows a feature prints its line).

**Negative controls** (rule 9):
- **The closure check rejects a wrong antiderivative:** for `x·eˣ`, the near-miss `x·eˣ` (the derivative is off
  by `eˣ`) and `(x + 1)·eˣ` (off by `2eˣ`) are refused at every sample point, while the printed answer is accepted.
- **A forgery of the integrand:** the right antiderivative of `x·eˣ` is refused as an antiderivative of `x²·eˣ`.
- **Fail closed:** inputs the tool cannot read or does not support give no verdict (`parseError`, `unsupported`).
- **Honest control for the radical refusal:** a rational input with the same shape is answered.
-/

open Risch.Tool Risch.Build

namespace Risch.Tool.TestU1

def r (s : String) : Outcome := run s

-- integral, checked by integrateC, plain text
#guard (r "x*exp(x)").verdict = "integral"
#guard (r "x*exp(x)").display = some "(x - 1)*exp(x)"
#guard (r "x*exp(x)").checked
#guard ((r "x*exp(x)").toText.splitOn "= (x - 1)*exp(x) + C").length == 2
-- forgiving input, same answer
#guard (r "∫ 2x e^x dx").display = some "(2*x - 2)*exp(x)"
-- notElementary, with its explanation
#guard (r "e^(x^2)").verdict = "notElementary"
#guard (r "e^(x^2)").notes.contains Explain.notElementary
#guard (r "exp(x)/x").verdict = "notElementary"
-- log|u| in the default form, log u in the checked form, and the explanation line
#guard (r "1/x").display = some "log|x|"
#guard (r "1/x").answer = some "log(x)"
#guard (r "1/x").notes.contains Explain.absLog
#guard (r "1/x").checked
#guard (r "1/(x^2-1)").display = some "-(1/2)*log|x + 1| + (1/2)*log|x - 1|"
-- the input's own log: no bars, and no absLog line when the answer has no new logarithm
#guard (r "log(x)/x").display = some "(1/2)*log(x)^2"
#guard !((r "log(x)/x").notes.contains Explain.absLog)
-- a sum over roots, with its line; not re-checked (display), said in the details
#guard (r "1/(x^2+1)").verdict = "integral"
#guard (r "1/(x^2+1)").notes.contains Explain.rootSum
#guard !(r "1/(x^2+1)").checked
-- refusals in plain words
#guard (r "sqrt(1-x^2)/x").verdict = "refused"
#guard (r "sqrt(1-x^2)/x").plainReason = some Explain.radical
#guard (r "sqrt(1-x^2)/x").obligations = ["1 - x^2"]
#guard (r "log(2)*x").plainReason = some Explain.logConst
#guard (r "1/(x-x)").plainReason = some Explain.undefined
-- honest control for the radical refusal: the same shape without the root is answered
#guard (r "(1-x^2)/x").verdict = "integral"
-- fail closed
#guard (r "cos(x)").verdict = "unsupported"
#guard (r "cos(x)").plainReason = some (Explain.trig "cos")
#guard (r "x^n").verdict = "unsupported"
#guard (r "x +* 2").verdict = "parseError"
#guard (r "foo(x)").verdict = "unsupported"   -- a constant times (x) (amendment 5), with a note
#guard ((r "x +* 2").toText.splitOn Explain.examples).length == 2
-- every verdict the library proves says so
#guard (r "x*exp(x)").notes.contains Explain.proved
#guard (r "e^(x^2)").notes.contains Explain.proved
-- the readings: main theorem and the also-proved ones
#guard ((r "x*exp(x)").main.map (·.thm)) = some "Risch.Build.integrateExpr_sound"
#guard ((r "e^(x^2)").also.map (·.thm)).contains "Risch.Analytic.AC1.integrateExpr_notElementary_on"

-- negative controls: the closure check refuses wrong antiderivatives and wrong integrands
def xex : Expr := .mul .x (.exp .x)
#guard (closure xex "(x - 1)*exp(x)").isSome
#guard (closure xex "x*exp(x)").isNone
#guard (closure xex "(x + 1)*exp(x)").isNone
#guard (closure (.mul (.zpow .x 2) (.exp .x)) "(x - 1)*exp(x)").isNone

end Risch.Tool.TestU1
