import Tool.Run
open Risch Risch.Tool Risch.Printed

/-!
# ADR 0076 §13: arctan as input, through the tool (part 2: log(1 + x²) with arctan, the Bee)

Each input is run once (`#guard` with a `let`), every claim about it in one guard: the interpreter runs the tool, so
repeated runs cost. Compiled times: 0.1–9.5 s each (log(1 + x²)·arctan x the slowest).
-/

namespace Risch.Tool.TestAdr76ArctanTool2

def o (s : String) := run s
def interval (r : Outcome) : Bool := r.holds.startsWith "On every"
def germ (r : Outcome) : Bool := (r.holds.splitOn "No interval is claimed").length > 1 ||
  (r.holds.splitOn "no interval is claimed").length > 1

-- the per-generator rule: log(1 + x²) before or after arctan x (the builder picks {log(1 + x²), log(1 − ix)} in one
-- order, the conjugate pair in the other), both printed (the same formula) and proved
#guard let r := o "log(1+x^2)*arctan(x)"; r.checked && (r.display.getD "") ==
  "(-1/4)*log(1 + x^2)^2 - (2*x - log(1 + x^2)*x)*arctan(x) + arctan(x)^2 + log(1 + x^2)"
#guard let r := o "arctan(x)*log(1+x^2)"; r.checked && (r.display.getD "") ==
  "(-1/4)*log(1 + x^2)^2 - (2*x - log(1 + x^2)*x)*arctan(x) + arctan(x)^2 + log(1 + x^2)"
-- the Integration Bee's arctan entries that the route takes: integral, proved as printed
#guard ["exp(x)*(log(1 + x^2) - 2*(1 + x)*arctan(x))", "(arctan(x) - x*arctan(x))/(1 - x + x^2 - x^3)",
  "sin(4*arctan(x))"].all fun s => let r := o s; r.verdict == "integral" && r.checked

end Risch.Tool.TestAdr76ArctanTool2
