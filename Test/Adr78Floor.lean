import Tool.FloorProd
import Tool.FinalClaim

/-!
# ADR 0078 §18: formulas with `⌊·⌋`, checked on the whole line

`Proved.byF` accepts shown texts of the tool, read back, with the evidence `Floor.certify` finds. **Negative controls**
(rules 9, 9b): each forgery keeps the honest evidence and changes one thing, and the honest file is accepted, so each is
refused for what it changes.
-/

open Risch.Printed Risch.Display.Atoms Risch.Tool

def T (s : String) : DExpr := (FinalClaim.readOne "x" [] s).getD .y
def ok (a f : String) : Bool := match Floor.certify (T a) (T f) with
  | some e => Proved.byF (T a) (T f) e
  | none => false
/-- the honest evidence for `a`, `f`, changed by `g`, against `a'`, `f'` -/
def forged (a f a' f' : String) (g : FloorEvidence → FloorEvidence) : Bool := match Floor.certify (T a) (T f) with
  | some e => !Proved.byF (T a') (T f') (g e)
  | none => false

def a1 : String := "(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋"
def f1 : String := "1/(2 + cos(x))"

#guard ok a1 f1
#guard ok "(2/3)·arctan((5·tan(x/2) + 4)/3) + (2π/3)·⌊(x + π)/(2π)⌋" "1/(5 + 4·sin(x))"
#guard ok "(2/√7)·arctan((2·tan(x/2) + 1)/√7) + (2π/√7)·⌊(x + π)/(2π)⌋" "1/(3 + cos(x) + sin(x))"
#guard ok "(1/4)·arctan(tan(x)/2) + (π/4)·⌊(2x + π)/(2π)⌋" "1/(5 + 3·cos(2x))"
#guard ok "(√2/6)·arctan((3·tan(3x/2) − 1)/(2·√2)) + (√2π/6)·⌊(3x + π)/(2π)⌋" "1/(3 − sin(3x))"
#guard ok "(1/√3)·arctan(3·tan(x)/√3) + (π/√3)·⌊(2x + π)/(2π)⌋" "−(1/(−2 + cos(2x)))"

/-! Forgeries: the honest evidence, unless changed. -/
#guard forged a1 f1 "(2/√3)·arctan(tan(x/2)/√3) + (π/√3)·⌊(x + π)/(2π)⌋" f1 id  -- half the period, shown only
#guard forged a1 f1 "(2/√3)·arctan(tan(x/2)/√3) + (π/√3)·⌊(x + π)/(2π)⌋" f1 fun e => { e with P := T "π/√3" }  -- and in the evidence
#guard forged a1 f1 "(2/√3)·arctan(tan(x/2)/√3) − (2π/√3)·⌊(x + π)/(2π)⌋" f1 fun e => { e with P := T "−2π/√3" }  -- wrong sign
#guard forged a1 f1 "(2/√3)·arctan(tan(x/2)/√3)" f1 id  -- no ⌊·⌋: it jumps
#guard forged a1 f1 "(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊x/(2π)⌋" f1 id  -- the steps in the wrong place
#guard forged a1 f1 "(2/√3)·arctan(tan(x)/√3) + (2π/√3)·⌊(2x + π)/(2π)⌋" f1 fun e => { e with q := 2 }  -- wrong q
#guard forged a1 f1 a1 "1/(2 + sin(x))" id  -- another integrand
#guard forged a1 f1 a1 f1 fun e => { e with jump := e.main }  -- the wrong certificate for the jump

/-! Large constants: `checkA` accepts, and formula and integrand are defined everywhere (`condLine`). -/
def big (a f : String) : Bool := (match Prod.certify (T a) (T f) with
  | some e => Proved.byA ⟨T a, []⟩ (T f) e
  | none => false) && (Risch.Display.defCond (T a)).all condLine && (Risch.Display.defCond (T f)).all condLine
#guard big "(1/√1000003)·arctan(x/√1000003)" "1/(x² + 1000003)"
#guard big "(1/√30000000000000183)·arctan(3·x/√30000000000000183)" "1/(3x² + 10000000000000061)"
#guard big "(1/2)·log(x² + 1000003) + (1/√1000003)·arctan(x/√1000003)" "(x + 1)/(x² + 1000003)"
#guard !big "(1/√1000003)·arctan(x/√1000003)" "1/(x² + 1000033)"  -- another integrand
#guard !condLine (.ne0 (T "x² − 3")) && !condLine (.ne0 (T "x²")) && !condLine (.pos (T "x² + 0")) && condLine (.pos (T "x² + 3"))

/-! Rational functions of `x`, by root isolation (`ratLine`): no real root accepted, a real root or the wrong sign refused. -/
#guard condLine (.ne0 (T "x² − x + 1")) && condLine (.ne0 (T "x^4 + x³ + x² + x + 1")) && condLine (.ne0 (T "−x² + x − 1"))
#guard condLine (.pos (T "x² − x + 1")) && condLine (.pos (T "(x² − x + 1)/(x² + x + 1)"))
#guard !condLine (.pos (T "−x² + x − 1"))  -- no root, but negative
#guard !condLine (.ne0 (T "x² − x − 1")) && !condLine (.ne0 (T "(x − 1)²")) && !condLine (.ne0 (T "x³ − x + 1")) && !condLine (.pos (T "x² − 2x + 1"))
#guard !condLine (.ne0 (T "0")) && !condLine (.ne0 (T "x − x"))
#guard !condLine (.ne0 (T "x² − 2000001·x + 1000001000000"))  -- the roots 1000000 and 1000001
#guard !ratLine false (.add (.zpow .x 2) (.param 0))  -- a parameter is not read as 0
#guard big "(2/√3)·arctan((2x − 1)/√3)" "1/(x² − x + 1)"
#guard big "(1/2)·log(x² − x + 1) + (1/√3)·arctan((2x − 1)/√3)" "x/(x² − x + 1)"

/-! An integrand not defined everywhere is refused (its condition), whatever the rest. -/
#guard (Risch.Display.defCond (T f1)).all condLine
#guard !(Risch.Display.defCond (T "1/(1 + 2·cos(x))")).all condLine
#guard !(Risch.Display.defCond (T "1/(1 + cos(x))")).all condLine
