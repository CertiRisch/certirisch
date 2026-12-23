import Tool.Run

/-!
# The display claims in both directions, on every route (the lead, 2026-12-23)

A status line that calls the shown formula proved stands only next to the formula the theorem is about
(`Outcome.theoremForm`); a line pointing to the proved form under `--details` has the theorem's formula there; and a
formula that is not the theorem's carries a line saying how it was obtained (`Outcome.claimsOk`).

Why: Preview.3 printed `∫ cos(x)³ dx = (3/4)·sin(x) + (1/12)·sin(3x) + C` with "Proved in Lean (--details for the
theorem).", while the theorem (`trig_floor`) is about the route's tan(x/2) form; the sin/cos form is a rewrite checked
numerically (121 whole-line trig answers of the comparison set). The earlier check read only one direction.
-/

open Risch.Tool

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- routeTrig3, whole line, a rewrite: the theorem's formula under --details, the rewrite's sentence
#guard (let o := r "cos(x)^3"
  o.claimsOk && o.display == some "(3/4)·sin(x) + (1/12)·sin(3x)" && o.notes.contains QIRoute.noteNumeric &&
  !o.notes.contains Explain.provedShort && (o.provedForm.map (has · "tan(x/2)")) == some true &&
  o.provedForm == o.theoremForm)
-- the arctangent collapse (a linear term): also a rewrite
#guard (let o := r "1/(cos(x/2))^0"; o.claimsOk && o.display == some "x" && o.notes.contains QIRoute.noteNumeric)
-- routeTrig3, whole line, the theorem's own formula (tan(x/2) and ⌊…⌋): proved as printed
#guard (let o := r "1/(2 + cos(x))"; o.claimsOk && o.notes.contains Explain.provedShort && o.theoremForm == o.display)
-- routeTrig3 on intervals: existence proved, the formula checked numerically
#guard (r "tan(x)").claimsOk
#guard (r "sec(x)").claimsOk
-- runQ: checkT / checkQ (proved as printed)
#guard (let o := r "x*sin(x)"; o.claimsOk && o.route == "runQ" && o.notes.contains QIRoute.noteCheckT)
#guard (r "exp(x)*sin(x)").claimsOk
-- integrateExpr: re-checked, and with a certificate (root sums)
#guard (let o := r "1/(x^2 - 1)"; o.claimsOk && o.route == "integrateExpr")
#guard (r "1/(x^4 + 1)").claimsOk
#guard (r "x*exp(x)").claimsOk
-- routeExpr6 (radicals), runE (a parameter), the ∛ display, C7a
#guard (r "sqrt(1 - x^2)").claimsOk
#guard (r "exp(a*x)").claimsOk
#guard (r "∛x").claimsOk
#guard (r "1/(x*∛(x^3+1))").claimsOk
#guard (r "y/x where y^2 = x^3 - x").claimsOk

-- negative controls, one per direction, each near an honest outcome
-- (a) Preview.3's cos(x)³: "Proved in Lean" next to the sin/cos rewrite, the theorem about the tan(x/2) form
def cosBefore : Outcome :=
  { input := "cos(x)^3", verdict := "integral", route := "routeTrig3", checked := true,
    display := some "(3/4)·sin(x) + (1/12)·sin(3x)", holds := "Holds for every real x.",
    theoremForm := some "(-2/3)*tan(x/2)^3/(tan(x/2)^2 + 1)^3", notes := [Explain.provedShort] }
#guard !cosBefore.claimsOk
-- its honest form passes (the rewrite's sentence, the theorem's formula under --details, the shown text checked)
def cosAfter : Outcome :=
  { cosBefore with notes := [QIRoute.noteNumeric], provedForm := cosBefore.theoremForm, numChecked := cosBefore.display }
#guard cosAfter.claimsOk
-- (d) "checked numerically" with no check of this run on exactly that text (none, or another text)
#guard !{ cosAfter with numChecked := none }.claimsOk
#guard !{ cosAfter with numChecked := some "(3/4)·sin(x) + (1/12)·sin(3x) + 1" }.claimsOk
-- (e) a theorem line about "the printed formula" next to a rewrite (Preview.3's --details for cos(x)³); the rewrite's
-- variant passes, and so does a line saying the printed formula is not proved
#guard !{ cosAfter with main := some rTrigFloor }.claimsOk
#guard { cosAfter with main := some rTrigFloorRw }.claimsOk
#guard { cosAfter with main := some rTrigCross }.claimsOk
-- the run itself: the checked text is the shown one
#guard (let o := r "cos(x)^3"; o.numChecked == o.display && o.main.map (·.thm) == some "Risch.Analytic.A6r.trig_floor" &&
  o.main.map (·.claim) == some rTrigFloorRw.claim)
-- (b) the rewrite's sentence with a --details form that is not the theorem's (the form itself rewritten)
#guard !{ cosAfter with provedForm := some "(3/4)·sin(x) + (1/12)·sin(3x)" }.claimsOk
-- (c) a formula that is not the theorem's, with no line saying how it was obtained (runE gets no default line)
#guard !{ cosBefore with route := "runE", notes := ["The |…| keeps each logarithm real where its argument is negative."] }.claimsOk
def cAfter : Outcome :=
  { cosBefore with route := "runE", display := cosBefore.theoremForm, notes := ["The |…| keeps each logarithm real."] }
#guard cAfter.claimsOk
