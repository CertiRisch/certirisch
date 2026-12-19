import Tool.Run
import Tool.Prod.HypK

/-!
# ADR 0065 C7a, step 1: the `hypK` producer's give-up bound (`findUKMaxRows`; known debt 2026-12-19-hypk-row-bound)

`findUK` set up `Σ deg q·m·k + m·Kinf` rows without a limit: on the inputs below it never finished (the first asks
for `2402·m` rows over `ℚ(√210)`; the second grows as about `m³` up to `m = 12`, about 35 s compiled). With the bound
(56 rows; the 45 entries of `corpus/route2_hypK_results.json` use at most 52) both give no offer, within this file's
time limit. **Honest controls:** two `hypK` corpus answers (`d = 2` and `d = −1`, and one using 52 rows) are kept.
-/

open Risch Risch.Tool Risch.Route Risch.G0

namespace Risch.Tool.TestC7aHypKCap

def problem (s : String) : Option XYProblem := match read s with
  | .ok l => toXY l.expr
  | .error _ => none

def offers (s : String) : Option Bool := (problem s).map fun p => (Prod.hypK p).isSome

-- the input that did not finish (Rubi 1.2.2.3 #643: 2402·m rows over ℚ(√210)): now no offer, at once
#guard offers "sqrt(x^4 + 3*x^2 + 2)/(5*x^2 + 7)^3" == some false
-- honest controls: corpus answers are kept
#guard offers "x*sqrt(2*x^4 + 3)" == some true
#guard offers "x^9/(1 - x^4)^(3/2)" == some true
-- the corpus answer with the most rows (52, at m = 4)
#guard offers "(3*x^2 + 2)*sqrt(x^4 + 5*x^2 + 3)/x^7" == some true

end Risch.Tool.TestC7aHypKCap
