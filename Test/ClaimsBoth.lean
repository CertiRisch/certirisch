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

-- routeTrig3, whole line, a rewrite proved as printed by the trig stopgap (read back, exact reprint, checkT/checkQ;
-- ADR 0074 §17 step A1 removes it): the checker's theorem first, the floor theorem's rewrite variant after it
#guard (let o := r "cos(x)^3"
  -- (ADR 0078's final claim, rule 14: the one checker proves it, not the trig stopgap)
  o.claimsOk && o.display == some "(3/4)·sin(x) + (1/12)·sin(3x)" &&
  !o.notes.contains Explain.provedShort && o.theoremForm == o.display &&
  o.main.map (·.thm) == some rAtoms.thm &&
  o.also.any (·.claim == rTrigFloorRw.claim))
-- a rewrite the stopgap cannot prove (the arctangent collapse to x; checkQ finds no witness): the theorem's formula
-- under --details, the rewrite's sentence
-- (ADR 0078's final claim, rule 14: the one checker proves `x` as printed against the integrand as typed and as read)
#guard (let o := r "(((cos((1/3)*x))^(0)) * (cos((1/2)*x) * sec((1/2)*x)))"
  o.claimsOk && o.display == some "x" && o.main.map (·.thm) == some rAtoms.thm && o.theoremForm == o.display)
-- "every real x" needs a proof that the formula and the integrand are defined everywhere (definedEverywhere_sound);
-- 2 + cos(x) is not covered yet (the constant-plus-sin/cos rule is step B), so −log(2 + cos(x)) is proved as printed
-- with the interval answers' sentence (a true "every real x" stated more weakly, listed in ADR 0070 §28.31)
-- (ADR 0078's final claim, rule 14: the one checker proves it; the printed claim is template 1 on each interval, not
-- "every real x"; the internal `holds` text is no longer printed for a claimed answer)
#guard (let o := r "sin(x)/(2+cos(x))"; o.claimsOk && o.main.map (·.thm) == some rAtoms.thm &&
  o.claim.kind == .shownProved && o.claim.where_ != .everywhere)
-- with both defined everywhere (cos(x)³), "every real x" stays, and --details names the theorem
#guard (let o := r "cos(x)^3"; o.holds == "Holds for every real x." &&
  -- (rule 14: analytic's condLine_sound, which includes definedEverywhere's conditions; was definedEverywhere_sound)
  o.detailNotes.any fun n => (n.splitOn "condLine_sound").length > 1)
-- on intervals: proved as printed
#guard (let o := r "tan(x)"; o.claimsOk && o.checked && o.main.map (·.thm) == some rAtoms.thm && o.theoremForm == o.display)
-- the stopgap's own controls: a wrong sign is refused by the check, a text that does not reprint exactly is refused
#guard (match parse "tan(x)" with
  | .ok src => (match TrigProved.provedTree "x" "log|cos(x)|" src with | .error .check => true | _ => false)
  | .error _ => false)
#guard (match parse "tan(x)" with
  -- (rule 14: the tree exactly as read back is checked, not a reprint, so this correct text is accepted; was .reprint)
  | .ok src => (match TrigProved.provedTree "x" "−(log|cos(x)|)" src with | .ok _ => true | _ => false)
  | .error _ => false)
#guard (match parse "tan(x)" with
  | .ok src => (match TrigProved.provedTree "x" "−log|cos(x)|" src with | .ok _ => true | _ => false)
  | .error _ => false)
-- routeTrig3, whole line, the theorem's own formula (tan(x/2) and ⌊…⌋): proved as printed
-- (rule 14, the lead, 2026-12-24: the tool builds this formula from the certificate, with no proof linking it to the
-- library's real form, so "in the library's own form", that form under --details; was proved as printed)
-- (rule 14, the final claim (the lead, 2026-12-24): proved as printed by analytic's floor check (`Proved.byF`); was "in the
-- library's own form")
#guard (let o := r "1/(2 + cos(x))"; o.claimsOk && o.claim.kind.isShown && o.theoremForm == o.display)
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
#guard (let o := r "(((cos((1/3)*x))^(0)) * (cos((1/2)*x) * sec((1/2)*x)))"; o.numChecked == o.display &&
  o.also.any (fun a => a.claim == rTrigFloorRw.claim || a.claim == rTrigFloorCheckedRw.claim))
-- (b) the rewrite's sentence with a --details form that is not the theorem's (the form itself rewritten)
#guard !{ cosAfter with provedForm := some "(3/4)·sin(x) + (1/12)·sin(3x)" }.claimsOk
-- (c) a formula that is not the theorem's, with no line saying how it was obtained (runE gets no default line)
#guard !{ cosBefore with route := "runE", notes := ["The |…| keeps each logarithm real where its argument is negative."] }.claimsOk
def cAfter : Outcome :=
  { cosBefore with route := "runE", display := cosBefore.theoremForm, notes := ["The |…| keeps each logarithm real."] }
#guard cAfter.claimsOk

-- the stopgap as a pass after the run (the lead, 2026-12-23: never at the cost of an answer): without it the answer
-- keeps the rewrite's sentence and passes the claims rule; the pass alone upgrades it, and also passes
def cosNoPass : Outcome := run "cos(x)^3" (proofPass := false)
#guard cosNoPass.notes.contains QIRoute.noteNumeric && cosNoPass.claimsOk && cosNoPass.sgKind == some true
#guard (stopgapPass cosNoPass).notes.contains QIRoute.noteCheckT && (stopgapPass cosNoPass).claimsOk &&
  (stopgapPass cosNoPass).display == cosNoPass.display
-- the pass leaves an unmarked answer alone
#guard (stopgapPass (run "x*exp(x)" (proofPass := false))).notes == (run "x*exp(x)" (proofPass := false)).notes

-- the analytic session's forgery (2026-12-23; rule 9b): `checkQ` accepts x·arctan(sin x / cos x) − x²/2 for x, whose
-- derivative is arctan(tan x) − x (−1.14… at x = 2, where the integrand is 2), but its difference fails `segCheck`
-- (Q3b-S's `SegOK`), so the stopgap refuses it; the honest sin(x) + x²/2 for x + cos(x) is accepted
#guard (match parse "x" with
  | .ok src => (match TrigProved.provedTree "x" "x*arctan(sin(x)/cos(x)) - (1/2)*x^2" src with
      | .ok _ => false | .error _ => true)
  | .error _ => false)
#guard (match parse "x + cos(x)" with
  | .ok src => (match TrigProved.provedTree "x" "x*arctan(sin(x)/cos(x)) - (1/2)*x^2 + sin(x)" src with
      | .ok _ => false | .error _ => true)
  | .error _ => false)
#guard (match parse "x + cos(x)" with
  | .ok src => (match TrigProved.provedTree "x" "sin(x) + (1/2)*x^2" src with | .ok _ => true | .error _ => false)
  | .error _ => false)
