import Tool.Run
open Risch Risch.Tool

/-! # The differential of a typed curve, and differentials left in a read-back (the lead, 2026-12-25)

After the final review 4: `y dy where y⁵ + y = x` was integrated in x with its `dy` ignored (and the answer said proved),
and `y dx where …` printed `∫ y dx dx`. Now a trailing `dx` before "where" is read as `dx` and printed once; any other
differential, a second `dx`, or a stray one is refused with a sentence; and the reader gives no tree for a text with a
differential left in it. Each input is run once. -/

namespace Risch.Tool.TestWhereDiff

def has (o : Outcome) (t : String) : Bool := (o.toResult.toText.splitOn t).length > 1

-- y dx: read as dx, printed once, proved as before
def ydx : Outcome := run "y dx where y^5+y=x"
#guard ydx.claim.kind == .shownProved && has ydx "∫ y dx = (5/6)x·y − (1/3)y² + C, where y⁵ + y = x" && !has ydx "dx dx"
#guard has ydx "Read as:  y, where y⁵ + y = x"
-- the same with the comma form
#guard (run "y, dx where y^5+y=x").claim.kind == .shownProved

-- y dy and x^2 dy: refused with the sentence (no claim, no formula)
def ydy : Outcome := run "y dy where y^5+y=x"
#guard ydy.verdict == "refused" && ydy.display.isNone && has ydy "integrating with respect to y (dy) is not supported"
#guard (run "x^2 dy where y^5+y=x").verdict == "refused"
-- t as the variable with a curve: refused the same way
#guard has (run "y dt where y^5+y=x") "integrating with respect to t (dt) is not supported"
-- y dx dx: refused (one differential)
#guard has (run "y dx dx where y^5+y=x") "Write the differential once"
-- dx in odd places
#guard has (run "dx y where y^5+y=x") "'dx' looks like a differential"
#guard has (run "y*dx*x dx where y^5+y=x") "'dx' looks like a differential"

-- without a curve (unchanged): x^2 dy integrates in y; t^2 dt in t; x^2 dx dx and dx x^2 are refused
def x2dy : Outcome := run "x^2 dy"
#guard x2dy.var == "y" && has x2dy "∫ x² dy = x²·y + C"
def t2dt : Outcome := run "t^2 dt"
#guard t2dt.var == "t" && t2dt.claim.kind == .shownProved && has t2dt "∫ t² dt = (1/3)t³ + C"
#guard (run "x^2 dx dx").verdict != "integral"
#guard (run "dx x^2").verdict != "integral"

/-! ## The reader: no tree for text with a differential left in it (negative controls) -/
#guard (FinalClaim.readOne "x" [] "y dy" (some "y")).isNone
#guard (FinalClaim.readOne "x" [] "x^2 dx").isNone
#guard (FinalClaim.readOne "t" [] "t^2 dt").isNone
-- honest controls: the same texts without the differential read back
#guard (FinalClaim.readOne "x" [] "y" (some "y")).isSome
#guard (FinalClaim.readOne "x" [] "x^2").isSome
-- the forgery the review found, built directly: the ∫ line "∫ y dy dx" no longer reads back to the integrand, so
-- checkC is not reached and there is no claim
def forged : Outcome :=
  { ydx with input := "y dy where y^5+y=x", readAs := some "y dy where y^5+y=x", integrand := none, claim := {} }
#guard (curveCheck forged "(5/6)*x*y - (1/3)*y^2").2 == false
-- honest control: the same outcome with the honest input passes
#guard (curveCheck { forged with input := "y where y^5+y=x", readAs := some "y where y^5+y=x" }
  "(5/6)*x*y - (1/3)*y^2").2 == true

/-! ## whereDiff itself -/
#guard whereDiff "y dx where y^5+y=x" == .ok "y where y^5+y=x"
#guard whereDiff "y where y^5+y=x" == .ok "y where y^5+y=x"
#guard whereDiff "x^2 dy" == .ok "x^2 dy"
#guard (whereDiff "y dy where y^5+y=x").toOption.isNone

end Risch.Tool.TestWhereDiff
