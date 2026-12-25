import Tool.Run

/-!
# ADR 0065 C7b in the tool: several radicals that merge into one (GC's wiring spec §5, 2026-12-21)

The guards of the spec's §5 through the tool (`Risch.Tool.run`), the printing in the input's own radicals (never the
merged `T^(1/m)`), and conservativity: the inputs `routeExpr6` and C7a answer today keep their route and verdict.
**Negative controls:** a branch-dependent merge (`√(4x) = 2√x`) never reaches C7b's run; dependent radicals are its
refusal. Inputs `routeExpr6` already answers (`√x·√(x + 1)`, two or more square roots) keep `routeExpr6`'s answer,
since it comes first: the spec's §5 listed them as C7b's.
-/

open Risch.Tool Risch.Build

namespace Risch.Tool.TestC7bTool

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2
def lowered (s : String) : Option Expr :=
  match analyze s (userInput := true) with
  | .ok inp => some inp.lowered.expr
  | .error _ => none

-- C7b's inputs: C7a's form 3 never sees them (`toXY` refuses two radicands)
#guard ["sqrt(x)*sqrt(x+1)", "sqrt(1/x)*sqrt(x+1)", "cbrt(x)*sqrt(x)", "sqrt(1-2*x)*(3*x+2)^(5/2)*sqrt(5*x+3)",
  "sqrt(x)*sqrt(4*x)"].all fun s => ((lowered s).bind Risch.Route.toXY).isNone

-- §5 (with the inputs `routeExpr6` already answers moved to the conservativity list below: `√x·√(x + 1)` is one):
-- integral, printed in the input's own radicals, never the merged `T^(1/m)`
#guard (let o := r "sqrt(1/x)*sqrt(x+1)"; let d := o.display.getD ""
  o.verdict == "integral" && o.route == "runC7b" && has d "sqrt(x + 1)" && o.holds == C7a.germShort "the roots" &&
  o.detailNotes.head? == some C7b.intSentenceB)
#guard (let o := r "sqrt(x^2+1)*sqrt(x^2-1)"; o.route == "runC7b")
-- (rule 14, the lead's decision for Preview.4, 2026-12-24: a typed curve's answer has no claim, and no theorem is named;
-- was: rC7bCube among the readings)
#guard (let o := r "cbrt(x)*sqrt(x)"; o.verdict == "integral" && o.route == "runC7b" &&
  o.claim.kind == .noClaim && o.main.isNone && o.also.isEmpty && o.notes.contains C7a.dispChecked)
#guard (let o := r "sqrt(1-2*x)*(3*x+2)^(5/2)*sqrt(5*x+3)"
  o.verdict == "notElementary" && o.route == "runC7b" && o.notes.head? == some (C7a.neShort []) &&
  o.detailNotes.head? == some C7b.neSentenceB &&
  !o.notes.contains C7a.dispChecked)
-- the reading cited is C7b's transfer theorem
-- (ADR 0078's final claim, rule 14: the one checker proves this formula as printed; its reading is now the main one,
-- the route's moves to `also`)
#guard ((r "sqrt(1/x)*sqrt(x+1)").main.map (·.thm)) == some rAtoms.thm &&
  (r "sqrt(1/x)*sqrt(x+1)").also.any (·.thm == "Risch.C7b.integrateMC_readsM")

-- negative controls: dependent radicals are C7b's refusal; a branch-dependent merge is not C7b's (unchanged)
#guard (let o := r "sqrt(x)*sqrt(4*x)"; o.verdict == "notAnswered" && o.route == "runC7b" &&
  o.plainReason == some C7b.dependentRefusal)
#guard (let o := r "sqrt(x)+sqrt(4*x)"; o.verdict == "notAnswered" && o.route != "runC7b")

-- conservativity: answers of routeExpr6 and C7a's form 3 keep their route and verdict
def kept : List (String × String × String) :=
  [("sqrt(x)*sqrt(x+1)", "routeExpr6", "integral"), ("0*sqrt(x)*sqrt(x+1)", "routeExpr6", "integral"),
   ("sqrt(x) + sqrt(x+1)", "routeExpr6", "integral"), ("1/(sqrt(x-1)*sqrt(x+1))", "routeExpr6", "integral"),
   ("1/(x*sqrt(x^4+1))", "routeExpr6", "integral"), ("sqrt(1-x^2)", "routeExpr6", "integral"),
   ("1/sqrt(x^3+1)", "routeExpr6", "notElementary"), ("(x+1)^(1/3)/x", "routeExpr6", "integral"),
   ("x^2/(x^3+1)^(2/3)", "runC7a", "integral"), ("1/(x^2+1)^(1/3)", "runC7a", "notElementary"),
   ("x^6*(1-x^3)^(1/3)/((1-x^3)*(1+x^3))", "runC7a", "integral")]
#guard kept.all fun (s, route, verdict) => let o := r s; o.route == route && o.verdict == verdict &&
  (if route == "routeExpr6" then !o.notes.contains C7a.dispChecked
   -- C7a's printed answers: the line exactly when printChecked printed it (no Σ; a Σ answer has its own checked line)
   else if route == "runC7a" && verdict == "integral" then
     o.notes.contains C7a.dispChecked == !(o.display.getD "").contains 'Σ'
   else true)

-- refusals of root inputs no route answers say which shape they are (the lead, 2026-12-21): nested roots name the
-- outer root; roots with exp or log; several roots that do not combine; none says roots are not answered in general
#guard (r "sqrt(x+sqrt(x))").plainReason == some (Explain.radical .nested (some "√(x + √x)"))
#guard (r "exp(x)*sqrt(x^3+1)").plainReason == some (Explain.radical .mixed (some "√(x³ + 1)"))
#guard (r "sqrt(x)*exp(sqrt(x+1))").plainReason.any (has · "together with exp or log")
#guard (r "sqrt(x^3+1)+sqrt(x^3+2)").plainReason.any (has · "other roots that do not combine into one root")
#guard ["sqrt(x+sqrt(x))", "exp(x)*sqrt(x^3+1)", "sqrt(x^3+1)+sqrt(x^3+2)"].all fun s =>
  (r s).verdict == "notAnswered" && !((r s).plainReason.any (has · "non-constant expressions"))
-- a ∛ inside the outer root is named as typed (its internal form would show in the outer root)
#guard (r "cbrt(x+cbrt(x))").plainReason == some (Explain.radical .nested (some "∛x inside another root"))
-- controls: the nested sentence is not given to a non-nested input, nor the mixed one to an input without exp/log
#guard !((r "sqrt(x^3+1)+sqrt(x^3+2)").plainReason.any (has · "Nested roots"))
#guard !((r "sqrt(x+sqrt(x))").plainReason.any (has · "together with exp or log"))

-- "The printed formula was checked numerically against the integrand." (`C7a.dispChecked`) only where DispCheck ran
-- and passed (the lead, 2026-12-21). Folded into guards that already run their inputs: C7a's printed answer in `kept`
-- and C7b's `cbrt(x)*sqrt(x)` (above) carry it; the negative controls, each a printed or decided answer that did not
-- go through DispCheck, do not: the `routeExpr6` answers in `kept`, C7b's notElementary (above), an exp/log answer
-- here, a sum over roots (Test/Adr65C7aRootSum.lean). The principal twin: Test/Adr70CbrtDisplay.lean.
#guard (let o := r "x*exp(x)"; o.verdict == "integral" && o.display.isSome && !o.notes.contains C7a.dispChecked)

end Risch.Tool.TestC7bTool
