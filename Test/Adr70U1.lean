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
#guard ((r "x*exp(x)").toText.splitOn "= (x − 1)·exp(x) + C").length == 2
-- forgiving input, same answer
#guard (r "∫ 2x e^x dx").display = some "(2*x - 2)*exp(x)"
-- notElementary, with its explanation
#guard (r "e^(x^2)").verdict = "notElementary"
#guard (r "e^(x^2)").notes.contains Explain.notElemShort
-- U4b (the lead, 2026-12-16): a claim, then the definition (complex constants; sin, cos, tan and inverses,
-- proved elementary in Test/Adr70ElemExamples.lean), then the proof line
#guard (r "e^(x^2)").notes.take 3 == [Explain.notElemShort, Explain.elemDef, Explain.provedShort]
#guard (r "exp(x)/x").notes.contains Explain.elemDef
-- ADR 0077 B2 (rule 14; the lead, 2026-12-23): the headline "… cannot be written as an elementary formula.", then
-- "Proved in Lean, not a failed search (see --details)."; the definition of "elementary" is under --details only
-- (choice (A)); was "No elementary formula has this derivative: proved, not a failed search." and the definition
#guard ((r "e^(x^2)").toText.splitOn "∫ e^(x²) dx cannot be written as an elementary formula.").length == 2
#guard ((r "e^(x^2)").toText.splitOn "Proved in Lean, not a failed search (see --details).").length == 2
#guard ((r "e^(x^2)").toText.splitOn "constants (complex too)").length == 1
-- (the details text wraps: compared with its line breaks and indentation collapsed)
def flatD (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))
#guard ((flatD (r "e^(x^2)").toDetails).splitOn "constants (complex too)").length == 2
#guard ((flatD (r "e^(x^2)").toDetails).splitOn "sin, cos, tan and their inverses").length > 1
-- the old definition (no complex constants, roots only) is gone
#guard ((r "e^(x^2)").toText.splitOn "numbers, + − × ÷").length == 1
#guard (r "exp(x)/x").verdict = "notElementary"
-- log|u| in the default form, log u in the checked form, and the explanation line
#guard (r "1/x").display = some "log|x|"
#guard (r "1/x").answer = some "log(x)"
#guard (r "1/x").notes.contains (Explain.absAt "x" ["0"])
#guard (r "1/x").checked
#guard (r "1/(x^2-1)").display = some "(1/2)*log|x - 1| - (1/2)*log|x + 1|"
-- the input's own log: no bars, and no absLog line when the answer has no new logarithm
#guard (r "log(x)/x").display = some "(1/2)*log(x)^2"
#guard !((r "log(x)/x").notes.contains Explain.absLog)
-- a sum over complex roots, with its line; not re-checked, and the note says so (UT-1, A1)
#guard (r "1/(x^2+1)").verdict = "integral"
#guard (r "1/(x^2+1)").display = some "arctan(x)"   -- a complex pair written out (the lead, 2026-12-16)
-- (1/(x^2+1) is now certified whole-line, U3; an integrand with a pole keeps the rewriting wording)
-- (ADR 0078's final claim, rule 14: was `!checked`; the one checker proves the shown formula as printed)
#guard (r "1/(x^3+1)").checked
#guard (r "1/(x^3+1)").notes.contains Explain.provedCompact
#guard !((r "1/(x^3+1)").notes.contains Explain.provedShort)
-- real roots written out (UT-1, B): √2 explicit, log|…|, factored over ℚ
#guard (r "1/(x^2-2)").display = some "(sqrt(2)/4)*log|(x - sqrt(2))/(x + sqrt(2))|"
#guard (((r "1/(x^5+x+1)").display.getD "").splitOn "Σ_{161*α^3").length == 2   -- the cubic stays as Σ, integer coefficients
#guard (r "1/(x^5+x+1)").notes.contains (Explain.rootSumLine 3 1 "161α³ − 23α² − 12α − 1")
-- refusals in plain words. U6 (ADR 0070 §14.6, rule 14): `sqrt(1-x^2)/x` was refused (a radical) and is answered now
-- through the g0 route; the elliptic radicand that stood in, `1/sqrt(x^3+1)`, is answered too since the Hyp family
-- was wired (§14.11, rule 14: refused → notElementary); a radical with an exponential stands in
#guard (r "sqrt(1-x^2)/x").verdict = "integral"
#guard (r "1/sqrt(x^3+1)").verdict = "notElementary"
#guard (r "exp(x)*sqrt(x^3+1)").kind = "refused"
#guard (r "exp(x)*sqrt(x^3+1)").verdict = "notAnswered"
-- refusals name the part of the input behind them (UT-1, E)
#guard (r "exp(x)*sqrt(x^3+1)").plainReason = some (Explain.radical .mixed (some "√(x³ + 1)"))
#guard (r "exp(x)*sqrt(x^3+1)").obligations = ["x^3 + 1"]
#guard (r "log(2)*x").plainReason = some (Explain.logConst (some "log(2)"))
#guard (r "2^x").plainReason = some (Explain.logConst (some "2^x"))
#guard (r "1/(x-x)").plainReason = some (Explain.undefined (some "1/(x − x)"))
-- honest control for the radical refusal: the same shape without the root is answered
#guard (r "(1-x^2)/x").verdict = "integral"
-- fail closed
-- old pins: `cos(x)` refused (`Explain.trig`); since U4 it is answered (ADR 0070 §14.3), so trig outside the route's
-- scope stands in. ADR 0076 Q4 (rule 14): `x*sin(x)` was unsupported and is answered now (`integral`, route
-- `runQ`, ADR 0076 §10); `sqrt(x)*sin(x)` (outside `InQI`) stands in, with the same reason
#guard (r "sqrt(x)*sin(x)").kind = "unsupported"
#guard ((r "sqrt(x)*sin(x)").plainReason.map (·.startsWith "Trigonometric input in this version")) = some true
#guard (r "x*sin(x)").verdict = "integral" && (r "x*sin(x)").route = "runQ"
#guard (r "cos(x)").verdict = "integral"
-- U5 (ADR 0070 §8.2, rule 14): `x^n` was refused (symbolic constants); it is answered now, so trig with a parameter
-- (which stays refused, D1) stands in
#guard (r "x^n").verdict = "integral"
#guard (r "a*sin(x)").kind = "unsupported"
#guard (r "x +* 2").kind = "parseError"
#guard (r "foo(x)").kind = "needsInput"   -- name(…): refused with a suggestion (amendment 5)
#guard ((r "x +* 2").toText.splitOn Explain.examples).length == 2
-- every verdict the library proves says so
#guard (r "x*exp(x)").notes.contains Explain.provedShort
#guard (r "e^(x^2)").notes.contains Explain.provedShort
-- every refusal is the one verdict, with exit code 2 in the CLI (UT-1, E)
-- U6 (rule 14): `sqrt(x)` is answered now ((2/3)·√x³), and `1/sqrt(x^3+1)` too (§14.11); a radical with an
-- exponential stands in
-- ADR 0076 Q4 (rule 14): `x*sin(x)` is answered now; `sqrt(x)*sin(x)` stands in
#guard ["sqrt(x)*sin(x)", "a*sin(x)", "x +* 2", "foo(x)", "exp(x)*sqrt(x^3+1)", "2^x", "1/(x-x)"].all fun s => (r s).verdict = "notAnswered"
-- the readings: main theorem and the also-proved ones
-- (rule 14, the final claim (the lead, 2026-12-24): the route's theorem among the readings; ADR 0078's checker's first
-- where it proves the shown formula; was the route's theorem first)
#guard ((r "x*exp(x)").main.toList ++ (r "x*exp(x)").also).any (·.thm == "Risch.Build.integrateExpr_sound")
#guard ((r "e^(x^2)").also.map (·.thm)).contains "Risch.Analytic.AC1.integrateExpr_notElementary_on"

-- negative controls: the closure check refuses wrong antiderivatives and wrong integrands
def xex : Expr := .mul .x (.exp .x)
#guard (closure xex "(x - 1)*exp(x)").isSome
#guard (closure xex "x*exp(x)").isNone
#guard (closure xex "(x + 1)*exp(x)").isNone
#guard (closure (.mul (.zpow .x 2) (.exp .x)) "(x - 1)*exp(x)").isNone

end Risch.Tool.TestU1
