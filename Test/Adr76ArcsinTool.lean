import Tool.Run
open Risch Risch.Tool Risch.Printed

/-! # ADR 0076 §16: arcsin and arccos as input, through the tool (each input run once) -/

namespace Risch.Tool.TestAdr76ArcsinTool

def o (s : String) := run s
def shown (s d iv : String) : Bool :=
  let r := o s
  r.route == "runQ" && r.verdict == "integral" && r.checked && r.display == some d && r.holds == QIRoute.holdsShown (some iv)
def refused (s : String) : Bool :=
  let r := o s
  r.verdict == "notAnswered" && r.plainReason == some (ArcRoute.scope "x")

#guard shown "arcsin(x)" "sqrt(1 - x^2) + arcsin(x)*x" "−1 < x < 1"
#guard shown "arccos(x)" "-sqrt(1 - x^2) + arccos(x)*x" "−1 < x < 1"
#guard shown "arcsin(x)/sqrt(1-x^2)" "(1/2)*arcsin(x)^2" "−1 < x < 1"
-- the write-back's fractions stay reduced (`composeN`; before it, no answer in 200 s)
#guard shown "x^2*arccos(x)" "(-1/9)*sqrt(1 - x^2)*(2 + x^2) + (1/3)*x^3*arccos(x)" "−1 < x < 1"
-- the wording: proved as printed, with the interval (never "checked numerically")
#guard let r := (o "arccos(x/2)"); r.displayFrom == "proved" && r.notes == [QIRoute.noteCheckT] && r.holds.startsWith "For −2 < x < 2"
-- the other spellings (parser only: each run costs): asin, sin⁻¹, sin^-1 are arcsin; acos, cos⁻¹ are arccos
#guard ["asin(x)", "sin⁻¹(x)", "sin^-1(x)"].all fun s => (parseD s).toOption.map (readSrcText ·.1) == some "arcsin(x)"
#guard ["acos(x)", "cos⁻¹(x)"].all fun s => (parseD s).toOption.map (readSrcText ·.1) == some "arccos(x)"
#guard let r := o "arcsin(x)/x"; r.verdict == "notElementary" && r.holds.startsWith "For −1 < x < 1, "
-- the review's A2: a logarithm is printed with a sign that is defined on the whole interval, or as (1/2)·log(…²)
#guard let d := (o "arcsin(x)+1/x").display.getD ""; (d.splitOn "log(").length > 1 && (d.splitOn "1/2)*log((").length > 1
#guard let ts := ArcRoute.samples (-1) 1; let l (q : ℚ) : DExpr := .log (.add .x (.rat q))
  !ArcRoute.definedWith ts .x (l (-2)) && !ArcRoute.definedWith ts .x (l 0) && ArcRoute.definedWith ts .x (l 2) &&
  ArcRoute.definedWith ts .x (ArcRoute.fixLogs ts (l (-2))) && ArcRoute.definedWith ts .x (ArcRoute.fixLogs ts (l 0))
-- what the route does not cover: its scope sentence, and nothing claimed
#guard ["arcsin(x^2)", "arcsin(x)*arccos(x)", "arcsin(x)*arcsin(2*x)", "arcsin(1/2)*x"].all refused
#guard (o "arcsin(a*x)").plainReason == some (Explain.trigParams "arcsin(a*x)")
-- the numeric evaluator reads arcsin
#guard (RealForm.evalF 0.5 (.arcsin .x)).any fun y => (y - 0.5235987755982989).abs < 1e-12

end Risch.Tool.TestAdr76ArcsinTool
