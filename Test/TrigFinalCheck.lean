import Tool.Run

/-!
# The trig route's arctan collapse, and the final check on every printed formula (the lead, 2026-12-22)

∫ (−cos 3x)⁰ dx printed `x + (2/3)·arctan(tan(3x/2))` (Preview.2 and Preview.3's first release build): the route's
answer `(2/3)·arctan(t)` was collapsed into the linear term `x`, but the term itself was not removed (it was H's first
term, without the leading "+ " the removal looked for), so the printed formula's derivative was 2. Fixed in
`trigOutcome`; and `finalCheck` now checks every printed formula, in the exact form shown, against the integrand.
**Controls:** the old output fails the check; a correct answer passes it.
-/

open Risch.Tool

namespace Risch.Tool.TestTrigFinalCheck

def srcOf (s : String) : Option Src := (parse s).toOption

-- the inputs the bug affected: the integrand reduces to a constant, so the route's answer is c·arctan(tan(qx/2))
#guard (run "(-cos(3*x))^0").display == some "x"
#guard (run "cos(x)^0").display == some "x"
#guard (run "sin(x)^2 + cos(x)^2").display == some "x"
#guard (run "(-cos(3*x))^0").verdict == "integral" && (run "sin(x)^2 + cos(x)^2").verdict == "integral"
-- each printed formula's derivative matches the integrand at every sample point checked
#guard (srcOf "(-cos(3*x))^0").any fun s => DispCheck.counts "x" s "x" finalPts == ((DispCheck.counts "x" s "x" finalPts).1, 0) &&
  (DispCheck.counts "x" s "x" finalPts).1 ≥ 3

-- control: the old output fails the final check (derivative 2 against 1), and finalCheck refuses to print it
#guard (srcOf "(-cos(3*x))^0").any fun s => (DispCheck.counts "x + (2/3)*arctan(tan(3x/2))" s "x" finalPts).2 > 0
def oldOutput : Outcome :=
  { input := "(-cos(3*x))^0", verdict := "integral", route := "routeTrig3", var := "x",
    display := some "x + (2/3)*arctan(tan(3x/2))" }
#guard (finalCheck "(-cos(3*x))^0" oldOutput).verdict == "unsupported" &&
  (finalCheck "(-cos(3*x))^0" oldOutput).display == none
-- control: a correct answer passes it unchanged
def goodOutput : Outcome :=
  { input := "x*exp(x)", verdict := "integral", route := "integrateExpr", var := "x", display := some "(x - 1)*exp(x)" }
#guard (finalCheck "x*exp(x)" goodOutput).verdict == "integral"

end Risch.Tool.TestTrigFinalCheck
