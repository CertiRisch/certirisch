import Tool.Run
open Risch Risch.Tool

/-! # "Not elementary" and "proved to exist" only about the integrand on the screen (the lead, 2026-12-25)

After the final review 4: `cos(x)/x/cos(x)^-1` was shown `∫ cos(x)/x/1/cos(x) dx` (which reads as `1/x`) under
"cannot be written as an elementary formula. Proved in Lean". Two fixes: the "Read as" form brackets the `1/cos(x)` it
writes for `cos(x)^-1` after a `/` and in a power (`Syntax.bracketDiv`), and `integrandGate` keeps a not-elementary or
existence claim only when the integrand on the screen reads back to the theorem's integrand. Each input is run once. -/

namespace Risch.Tool.TestIntegrandGate

def has (o : Outcome) (t : String) : Bool := (o.toResult.toText.splitOn t).length > 1
def raw (s : String) : Outcome := runAfterDiff s (proofPass := false)

/-! ## The display: brackets where the rewritten quotient needs them (every trig function) -/
def rf (s : String) : String := match parseRaw s with | .ok t => readSrcText t | .error _ => ""
#guard rf "cos(x)/x/cos(x)^-1" == "cos(x)/x/(1/cos(x))"
#guard rf "x/cos(x)^-1" == "x/(1/cos(x))"
#guard rf "x/sin(x)^-2" == "x/(1/sin(x)^2)"
#guard ["sin", "cos", "tan", "cot", "sec", "csc"].all fun f => rf s!"x/{f}(x)^-1" == s!"x/(1/{f}(x))"
#guard rf "2^(cos(x)^-1)" == "2^(1/cos(x))"
-- through a minus (analytic, 2026-12-25)
#guard rf "x/-cos(x)^-1" == "x/(-1/cos(x))"
-- through two or three minus signs (analytic on 314e76116: `x/--cos(x)^-1` was shown `x/−−1/cos(x)`)
#guard rf "x/--cos(x)^-1" == "x/(--1/cos(x))"
#guard rf "x/---sin(x)^-2" == "x/(---1/sin(x)^2)"
#guard rf "2^(--cos(x)^-1)" == "2^(--1/cos(x))"
-- and the run answers it with the bracketed text on its "Read as" line (it reads as x·cos(x))
#guard let o := run "x/--cos(x)^-1"; o.verdict == "integral" && o.readAs == some "x/(--1/cos(x))"
-- no brackets where none are needed
#guard rf "sec(x)^-1" == "1/sec(x)"
#guard rf "tan(x)^-1/x" == "1/tan(x)/x"
-- the reader agrees: the bracketed text reads as x·cos(x), not x/cos(x)
#guard (FinalClaim.readOne "x" [] "x/(1/cos(x))").isSome

/-! ## The gate, with a planted wrong integrand text -/
-- honest: exp(x²) keeps its not-elementary claim
def ne : Outcome := raw "exp(x^2)"
#guard ne.verdict == "notElementary" && integrandShownMatches ne
#guard (integrandGate ne).verdict == "notElementary"
-- planted: the same answer with "Read as" exp(x³): no claim, and the text says why
def nePlanted : Outcome := { ne with readAs := some "exp(x^3)" }
#guard !integrandShownMatches nePlanted
#guard (integrandGate nePlanted).verdict == "notAnswered"
#guard (integrandGate nePlanted).plainReason == some ("The integrand could not be printed so that it reads back as " ++
  "exactly the integrand the proof is about, so no result is claimed for it.")
-- planted on the ∫ line only (the integrand field the headline prints)
#guard (integrandGate { ne with integrand := some "exp(x^3)" }).verdict == "notAnswered"
-- existence (not printed): honest kept, planted refused
def ex : Outcome := raw "sqrt(x+1000)^3"
-- (its claim, .notPrinted, is filled in when the result is printed: the gate applies the same test)
#guard ex.verdict == "notAnswered" && integrandShownMatches ex && (integrandGate ex).verdict == "notAnswered" &&
  has (integrandGate ex) "Proved in Lean (see --details)."
#guard (integrandGate { ex with readAs := some "sqrt(x+1001)^3" }).verdict == "notAnswered"
-- a typed curve's not-elementary answer: honest kept; a different curve on the "Read as" line refused
def neC : Outcome := raw "y where 2*y^3 + y = x^2"
#guard neC.verdict == "notElementary" && (integrandGate neC).verdict == "notElementary"
#guard (integrandGate { neC with readAs := some "y where 2*y^3 + y = x^3" }).verdict == "notAnswered"
-- F: the headline's own curve clause (from `integrand`) is checked too
#guard (integrandGate { neC with integrand := some "y where 2*y^3 + y = x^3" }).verdict == "notAnswered"
-- an integral answer is not touched by the gate (its claim is the final check's)
#guard (integrandGate (raw "x*exp(x)")).verdict == "integral"

/-! ## negPow before looseSame (the lead, 2026-12-25): the reciprocal forms agree, and only they -/
def rd (s : String) : Option Risch.Printed.DExpr := FinalClaim.readOne "x" [] s
def lsn (a b : String) : Bool := match rd a, rd b with
  | some p, some q => Risch.Display.Atoms.looseSameNeg p q
  | _, _ => false
-- honest: accepted
#guard lsn "tan(x)^-1" "1/tan(x)" && lsn "tan(x)^-1/x" "1/tan(x)/x" && lsn "x/cos(x)^-1" "x/(1/cos(x))"
#guard lsn "x^-1" "1/x" && lsn "sin(x)^-2" "1/sin(x)^2" && lsn "cos(x)/x/cos(x)^-1" "cos(x)/x/(1/cos(x))"
-- the signed looseSame alone still refuses them (unchanged)
#guard match rd "tan(x)^-1", rd "1/tan(x)" with | some p, some q => !Risch.Display.Atoms.looseSame p q | _, _ => false
-- negative controls: u^(−2) against 1/u; u^(−1) against u; 1/u^k with another u; the review's 1/x
#guard !lsn "tan(x)^-2" "1/tan(x)"
#guard !lsn "tan(x)^-1" "tan(x)"
#guard !lsn "tan(x)^-2" "1/cot(x)^2" && !lsn "x^-3" "1/(x+1)^3"
#guard !lsn "cos(x)/x/cos(x)^-1" "cos(x)/x/1/cos(x)" && !lsn "cos(x)/x/cos(x)^-1" "1/x"

/-! ## An integrand no tree represents (∛): the screen must show the input as typed -/
def cb : Outcome := raw "cbrt((x*x+1))"
#guard cb.verdict == "notElementary" && integrandShownMatches cb
-- a planted cbrt text: refused
#guard !integrandShownMatches { cb with readAs := some "cbrt((x*x+2))", integrand := some "cbrt((x*x+2))" }
#guard !integrandShownMatches { cb with readAs := some "cbrt(x*x)+1" }
-- cbrt(x^2+1) keeps its verdict
#guard (run "cbrt(x^2+1)").verdict == "notElementary"
-- the syntax comparison is with the input as typed, never with the "Read as" rewrite: the review's unbracketed text,
-- planted on a not-elementary answer, is refused even though it equals the old rewrite of the input
def neT : Outcome := raw "tan(x)^-1/x"
#guard neT.verdict == "notElementary" && integrandShownMatches neT
def plantedRev : Outcome :=
  { neT with input := "cos(x)/x/cos(x)^-1", readAs := some "cos(x)/x/1/cos(x)", integrand := some "cos(x)/x/1/cos(x)",
             routeIntegrand := none }
#guard !integrandShownMatches plantedRev

/-! ## RootOf inputs: C7a's own reader on the screen text -/
def ro : Outcome := raw "x*RootOf(y^3 - x - 1)"
#guard integrandShownMatches ro && (integrandGate ro).verdict == ro.verdict
-- planted: another curve, or another integrand, on the "Read as" line
#guard !integrandShownMatches { ro with readAs := some "x*RootOf(y^3 - x - 2)", integrand := some "x*RootOf(y^3 - x - 2)" }
#guard !integrandShownMatches { ro with readAs := some "x^2*RootOf(y^3 - x - 1)", integrand := some "x^2*RootOf(y^3 - x - 1)" }

/-! ## End to end -/
-- the review's input: no "not elementary" under an integrand that reads differently
#guard let o := run "cos(x)/x/cos(x)^-1"; !has o "cos(x)/x/1/cos(x)" && o.verdict == "notElementary" &&
  has o "cos(x)/x/(1/cos(x))"
#guard (run "tan(x)^-1/x").verdict == "notElementary"
#guard let o := run "x/cos(x)^-1"; !has o "x/1/cos(x)"

end Risch.Tool.TestIntegrandGate
