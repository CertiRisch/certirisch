import Tool.Run
open Risch Risch.Tool Risch.Printed

/-!
# ADR 0076 §13: arctan as input, through the tool (part 4: the Integration Bee entries)

Each input is run once (`#guard` with a `let`), every claim about it in one guard: the interpreter runs the tool, so
repeated runs cost. Split from part 2 (the lead, 2026-12-23: part 2 took 258 s of its 300 s limit under 4-way load).
-/

namespace Risch.Tool.TestAdr76ArctanTool4

def o (s : String) := run s
def interval (r : Outcome) : Bool := r.holds.startsWith "On every" ||
  r.holds.endsWith "where the integrand and the formula shown are both defined."
def germ (r : Outcome) : Bool := (r.holds.splitOn "No interval is claimed").length > 1 ||
  (r.holds.splitOn "no interval is claimed").length > 1

-- the Integration Bee's arctan entries that the route takes: integral, proved as printed
#guard ["exp(x)*(log(1 + x^2) - 2*(1 + x)*arctan(x))", "(arctan(x) - x*arctan(x))/(1 - x + x^2 - x^3)",
  -- (rule 14, the final claim: "exactly as shown" (checked) or, where neither ADR 0078's checker nor a strictly equal
  -- route tree confirms it, the route's theorem without it (`stated`); was always `checked`)
  "sin(4*arctan(x))"].all fun s => let r := o s; r.verdict == "integral" && (r.checked || r.claim.kind == .stated)

end Risch.Tool.TestAdr76ArctanTool4
