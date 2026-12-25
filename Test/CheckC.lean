import Tool.Run
open Risch Risch.Tool

/-! # checkC, the fourth checker (the lead, 2026-12-24)

A typed curve's formula is "Proved in Lean, exactly as shown" only when the curve, the integrand and the formula read back
from the finished text pass `Proved.byC`, and a rational point passes `branchAt` (`Proved.byC_branch`). Each input is run
once. -/

namespace Risch.Tool.TestCheckC

def sent (c fy : String) : String :=
  s!"Proved in Lean, exactly as shown, for every continuous real y(x) with {c}, on each interval where {fy} ≠ 0 and " ++
    "the integrand and the formula shown are defined (see --details)."

def button : Outcome := run "y where y^5+y=x"
/-- `curveCheck` and the final claim's step 0, as `proofPass0` runs them on a typed curve. -/
def curveC (o : Outcome) (disp : String) : Outcome :=
  let (oc, ok) := curveCheck o disp
  if ok then finalClaim oc none none (fun _ _ => none) (curveOk := true) else oc

-- the page's button: the lead's sentence, the curve through the printer, and the theorem
#guard button.display == some "(5/6)*x*y - (1/3)*y^2"
#guard button.claim.kind == .shownProved && button.main.map (·.thm) == some "Risch.Tool.Proved.byC_branch"
-- each reading says only what its theorem gives: the point (byC_branch) and every branch (byC_sound; analytic, 2026-12-25)
#guard button.also.map (·.thm) == ["Risch.Tool.Proved.byC_sound"]
#guard button.toResult.holds == some (sent "y⁵ + y = x" "5y⁴ + 1")
#guard (button.toText).contains "∫ y dx = (5/6)x·y − (1/3)y² + C, where y⁵ + y = x"
#guard (button.toText).contains "Read as:  y, where y⁵ + y = x"
-- the same curve written the other way round
#guard (run "y where x = y^5 + y").toResult.holds == some (sent "x = y⁵ + y" "5y⁴ + 1")
-- the derivative's sign is normalized (the condition is ≠ 0)
#guard fyText (curveOfText "x - y^5 - y = 0").get! == some "5*y^4 + 1"
#guard fyText (curveOfText "y^2 = x^2 + 1").get! == some "2*y"

/-! ## Negative controls (each near an honest answer) -/

-- (1) a wrong formula in the display: checkC refuses it
#guard (curveC { button with display := some "(5/6)*x*y - (1/4)*y^2", claim := {} } "(5/6)*x*y - (1/4)*y^2").claim.kind
  != .shownProved
-- (2) a curve on the screen that is not the typed one ("Read as" with another curve): the curves differ, no claim
#guard (curveC { button with readAs := some "y where y^5 + 2*y = x", claim := {} } "(5/6)*x*y - (1/3)*y^2").claim.kind
  != .shownProved
-- (3) no real point: on y² = −x² − 1, checkC accepts the formula (its witnesses' denominators x² + 1 have no real zero),
-- but the curve has no real point, so branchAt finds none and there is no claim; on y² = x² + 1 the same formula shape is
-- proved (positive control)
def noPt : Outcome :=
  { input := "x*y where y^2 = -x^2 - 1", verdict := "integral", display := some "((1/3)*x^2 + 1/3)*y",
    readAs := some "x*y where y^2 = -x^2 - 1" }
def withPt : Outcome :=
  { input := "x*y where y^2 = x^2 + 1", verdict := "integral", display := some "((1/3)*x^2 + 1/3)*y",
    readAs := some "x*y where y^2 = x^2 + 1" }
#guard (curveC withPt "((1/3)*x^2 + 1/3)*y").claim.kind == .shownProved
#guard (curveC noPt "((1/3)*x^2 + 1/3)*y").claim.kind != .shownProved
-- checkC alone accepts the no-point answer (so the refusal above is branchAt's)
#guard
  let F := (curveOfText "y^2 = -x^2 - 1").get!
  let C := CurveProved.curveOf F
  let t := (FinalClaim.readOne "x" [] "((1/3)*x^2 + 1/3)*y" (some "y")).get!
  let f := (FinalClaim.readOne "x" [] "x*y" (some "y")).get!
  match CurveProved.invMod C (Risch.Display.Curve.reduce C C.Fy) with
  | some W => Proved.byC ⟨t, []⟩ f C W (CurveProved.witsFor C [t, f])
  | none => false
-- (4) checkC's witness denominators must be nonzero at every real point: y² = x (W = y/(2x)) gets no claim
#guard (run "y where y^2 = x").claim.kind == .noClaim

end Risch.Tool.TestCheckC
