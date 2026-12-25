import Tool.Run
open Risch Risch.Tool

/-! # The differential of a typed curve, and differentials left in a read-back (the lead, 2026-12-25)

After the final review 4: `y dy where y⁵ + y = x` was integrated in x with its `dy` ignored (and the answer said proved),
and `y dx where …` printed `∫ y dx dx`. Now a trailing `dx` before "where" is read as `dx` and printed once; any other
differential, a second `dx`, or a stray one is refused with a sentence; and the reader gives no tree for a text with a
differential left in it. Each input is run once. -/

namespace Risch.Tool.TestWhereDiff

/-- The text contains `t`, whitespace (line breaks of the terminal layout) collapsed. -/
def has (o : Outcome) (t : String) : Bool :=
  let sq (u : String) : String := String.ofList (u.toList.foldl (fun acc c =>
    if c.isWhitespace then (if acc.getLast? == some ' ' then acc else acc ++ [' ']) else acc ++ [c]) [])
  ((sq o.toResult.toText).splitOn (sq t)).length > 1

-- y dx: read as dx, printed once, proved as before
def ydx : Outcome := run "y dx where y^5+y=x"
#guard ydx.claim.kind == .shownProved && has ydx "∫ y dx = (5/6)x·y − (1/3)y² + C, where y⁵ + y = x" && !has ydx "dx dx"
#guard has ydx "Read as:  y, where y⁵ + y = x"
-- the same with the comma form
#guard (run "y, dx where y^5+y=x").claim.kind == .shownProved

-- y dy and x^2 dy: refused with the sentence (no claim, no formula)
def ydy : Outcome := run "y dy where y^5+y=x"
#guard ydy.verdict == "notAnswered" && ydy.display.isNone && has ydy "integrating with respect to y (dy) is not supported"
#guard (run "x^2 dy where y^5+y=x").verdict == "notAnswered"
#guard has ydy ("In \"r where F = 0\", y is a function of x and the integral is taken with respect to x; integrating " ++
  "with respect to y (dy) is not supported. Write the integrand without dy, or end it with dx.")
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

/-! ## RootOf inputs and a leading ∫ (analytic's review of 25feb4790, 2026-12-25) -/
-- A: two different RootOf: refused (C7a read only the first, as one y); the same curve twice is not
#guard has (run "RootOf(y^3-x-1)*RootOf(y^3-x-2)") "This version reads one RootOf(…) per integrand"
#guard has (run "RootOf(2*y^3+y-x^2)+RootOf(2*y^3+y-x)") "This version reads one RootOf(…) per integrand"
#guard (whereDiff "RootOf(2*y^3+y-x^2) - RootOf(2*y^3 + y - x^2)").toOption.isSome
-- B: a y outside every RootOf: refused
#guard has (run "y*RootOf(y^3-x-1)") "Outside RootOf(…), y is not the root"
#guard (whereDiff "RootOf(y^3-x-1)*(y+1)").toOption.isNone && (whereDiff "y+RootOf(2*y^3+y-x^2)").toOption.isNone
-- C: RootOf with a differential: dx read once, dy / dt refused
#guard whereDiff "RootOf(y^3-x-1) dx" == .ok "RootOf(y^3-x-1)"
#guard has (run "RootOf(y^3-x-1) dy") "integrating with respect to y (dy) is not supported"
#guard (whereDiff "RootOf(2*y^3+y-x^2) dt").toOption.isNone
-- honest: RootOf(y^3-x-1) dx keeps its answer (the same as without dx)
#guard (run "RootOf(y^3-x-1) dx").verdict == (run "RootOf(y^3-x-1)").verdict
-- E: a leading ∫ on a typed curve is printed once
def intW : Outcome := run "∫ y where y^5+y=x"
#guard !has intW "∫ ∫" && intW.claim.kind == .shownProved
#guard whereDiff "∫ y dx where y^5+y=x" == .ok "y where y^5+y=x"
-- the refusals are "not answered" with kind "refused", as other refusals
#guard let o := run "y dy where y^5+y=x"; o.verdict == "notAnswered" && o.kind == "refused"

/-! ## whereDiff itself -/
#guard whereDiff "y dx where y^5+y=x" == .ok "y where y^5+y=x"
#guard whereDiff "y where y^5+y=x" == .ok "y where y^5+y=x"
#guard whereDiff "x^2 dy" == .ok "x^2 dy"
#guard (whereDiff "y dy where y^5+y=x").toOption.isNone

end Risch.Tool.TestWhereDiff

-- nothing taken off: the input as typed (Test/Adr70ReadAsInput's comma inputs; found by the Tool-text run on 9088e49d3,
-- where the rebuilt `r where F` lost the comma and turned `y/x,,` into `y/x,`)
#guard whereDiff "1/(3y^2 + 1), where y^3 + y = x^3 + 1" == .ok "1/(3y^2 + 1), where y^3 + y = x^3 + 1"
#guard whereDiff "y/x,, where y^2 = x^3 - x" == .ok "y/x,, where y^2 = x^3 - x"
#guard (run "y/x,, where y^2 = x^3 - x").kind == "refused"
-- something taken off: the typed comma stays, a second comma is still refused
#guard whereDiff "y dx, where y^5+y=x" == .ok "y, where y^5+y=x"
#guard (run "y/x,, dx where y^2 = x^3 - x").kind == "refused"
#guard (run "y/x dx, where y^2 = x^3 - x").verdict == (run "y/x where y^2 = x^3 - x").verdict

-- `∫` at most once, at the start (analytic on 314e76116: the reader skipped every `∫`, so `∫ ∫ x^2` was answered as the
-- single integral, and `∫ ∫ y where …` printed `∫ ∫ y dx = …`)
def refusedInt (s : String) : Bool :=
  let o := run s; o.verdict == "notAnswered" && o.kind == "refused" && (o.plainReason.getD "").startsWith "Write ∫ at most once"
#guard ["∫ ∫ x^2", "∫∫x", "∫ x^2 ∫", "x^2 ∫ dx", "x ∫ x", "∫ ∫ y where y^5+y=x", "∫ ∫ RootOf(y^3-x-1)"].all refusedInt
-- honest controls: one leading ∫ is read as before
#guard !refusedInt "∫ x^2" && (run "∫ x^2").verdict == "integral" && (run "∫ x^2 dx").verdict == "integral"
#guard (run "∫ y dx where y^5+y=x").verdict == "integral" && (run "  ∫ x^2").verdict == "integral"
-- the headline of a refusal here is the input as typed, with ∫ and dx only where it has none (analytic on 314e76116: a
-- refused `y dy where …` was headed `∫ y dy dx`)
def head (s : String) : String := headlineLhs (run s)
#guard head "y dy where y^5+y=x" == "∫ y dy"
#guard head "x^2 dy" == "∫ x^2 dy" || (run "x^2 dy").reason != some whereDiffReason
#guard head "y dx dx where y^5+y=x" == "∫ y dx dx"
#guard head "∫ ∫ x^2" == "∫ ∫ x^2 dx"
#guard head "RootOf(y^3-x-1) dy" == "∫ RootOf(y^3-x-1) dy"
#guard head "y*RootOf(y^3-x-1)" == "∫ y*RootOf(y^3-x-1) dx"
-- control: other headlines are unchanged (through the input's printer)
#guard head "x^2" == "∫ x² dx" || head "x^2" == "∫ x^2 dx"
#guard (run "x^2").reason != some whereDiffReason

-- the curve has no differential (the final review 6: `y where y^3+y-x dy = 0` was answered as if `dy` were not there)
def curveDiff (s : String) : Bool :=
  let o := run s; o.kind == "refused" &&
    (o.plainReason.getD "").startsWith "The curve after \"where\" is an equation in x and y, with no differential"
#guard ["y where y^3+y-x dy = 0", "y where y^3+y = x dx", "y where dy^3+y=x", "y dx where y^3+y = x dx"].all curveDiff
-- controls: the same curve without it, and a dx before "where", are read as before
#guard (run "y where y^3+y-x = 0").verdict == "integral" && (run "y dx where y^3+y = x").verdict == "integral"
