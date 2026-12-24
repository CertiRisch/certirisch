import Tool.Run
open Risch Risch.Tool Risch.Printed

/-!
# ADR 0076 §13: arctan as input, through the tool

Each input is run once (`#guard` with a `let`), every claim about it in one guard: the interpreter runs the tool, so
repeated runs cost. Compiled times: 0.1–9.5 s each (log(1 + x²)·arctan x the slowest).
-/

namespace Risch.Tool.TestAdr76ArctanTool

def o (s : String) := run s
def interval (r : Outcome) : Bool := r.holds.startsWith "On every" ||
  r.holds.endsWith "where the integrand and the formula shown are both defined."
def germ (r : Outcome) : Bool := (r.holds.splitOn "No interval is claimed").length > 1 ||
  (r.holds.splitOn "no interval is claimed").length > 1

-- both spellings, printed back as arctan; proved as printed (checkQ) with the interval reading
#guard let r := o "arctan(x)"; r.route == "runQ" && r.verdict == "integral" && r.checked &&
  r.notes == [QIRoute.noteCheckT] && interval r && (r.display.getD "").startsWith "arctan(x)*x"
#guard let r := o "atan(x)"; r.verdict == "integral" && r.checked && (r.display.getD "").startsWith "arctan(x)*x"
#guard let r := o "x*arctan(x)"; r.checked && interval r
-- arctan's argument without a leading minus (cosmetic)
#guard let r := o "arctan(x)/(1+x^2)"; r.checked && (r.display.getD "") == "(1/2)*arctan(x)^2"
-- arctan(x + 1): AdmQ fails (val0 condition), (b′)'s anchor c = −1 passes (ADR 0076 §15): the interval reading, proved
-- as printed (before §15: germ wording, checked numerically); e^{3x}·arctan(eˣ) has no anchor: germ
-- (rule 14, the final claim: checked, or the route's theorem without "exactly as shown" (`stated`))
#guard let r := o "arctan(x+1)"; r.verdict == "integral" && interval r && (r.checked || r.claim.kind == .stated)
-- (ADR 0078's final claim, rule 14: was `germ r && !checked`; proved as printed by the one checker)
#guard let r := o "exp(3*x)*arctan(exp(x))"; r.verdict == "integral" && r.checked
-- exp(arctan x): notElementary with the interval form (not a square-root refusal)
#guard let r := o "exp(arctan(x))"; r.verdict == "notElementary" && interval r
-- the builder's refusals, worded for arctan (the lead's texts); an unrelated expRoot keeps its text
#guard ((o "cos(arctan(x))").plainReason.getD "").startsWith "arctan inside sin or cos gives a square root"
#guard ((o "sin(arctan(x))").plainReason.getD "").startsWith "arctan inside sin or cos gives a square root"
#guard ((o "arctan(1)*x").plainReason.getD "").startsWith "arctan of a number (arctan(1) = π/4)"
-- (nested exponentials: the rebasing producer cannot help, ADR 0076 §14)
#guard ((o "sin(exp(x/2))*exp(x/3)").plainReason.getD "").startsWith "The exponentials in the input"
-- arcsin is `ArcRoute`'s (§16; it was refused by name before): Test/Adr76ArcsinTool.lean

end Risch.Tool.TestAdr76ArctanTool
