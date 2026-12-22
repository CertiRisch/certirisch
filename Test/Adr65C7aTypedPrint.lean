import Tool.Run

/-!
# ADR 0065 §29.16: printing a typed curve's answer (step 1 of the printing plan; the lead, 2026-12-20)

A typed curve's integral (`r where F(x, y) = 0`) is printed in `x` and `y` only after `C7aPrint.branchCheck` (along
each real branch, isolated by Sturm sequences over `ℚ`, followed by Newton's method), the round trip in `x` and `y`
(`C7aPrint.displayOkXY`) and the Unicode check.
- **Printed:** the showcase candidates of §29.14 (the Bring radical `y⁵ + y = x`; the nodal cubic's `1/y` and `x/y`;
  `y³ + y = x`'s `y` and `1/(3y² + 1)`), a non-monic curve (`x·y² = 1`: the run's `Y = x·y` rewritten in `y`), a
  singular genus-1 curve (since §29.15).
- **Not printed:** a `RootOf` input (the hint to write it with `where`).
- **Negative controls (rules 9, 9b):** a wrong coefficient; a forgery right on one branch and wrong on the other
  (`(2/3)·x·|y|` on `y² = x`); a formula right only up to a branch-dependent factor; a constant multiple of the right
  answer; the round trip against a different exact form; a curve with no real points at the samples; a display in
  which the placeholder survives.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestC7aTypedPrint

def disp (s : String) : Option String := (run s).display

-- the showcase (§29.14), printed after the checks
#guard disp "y where y^5 + y = x" == some "(5/6)*x*y - (1/3)*y^2"
#guard disp "1/y where y^2 = x^2*(x+1)" == some "log|(-(1/2)*x - 1)/x + y/x^2|"
#guard disp "x/y where y^2 = x^2*(x+1)" == some "2*y/x"
#guard disp "y where y^3 + y = x" == some "(3/4)*x*y - (1/4)*y^2"
#guard disp "1/(3*y^2 + 1) where y^3 + y = x" == some "y"
-- a non-monic curve: the run's Y = x·y is rewritten in y (not "−2·(x·y)/x")
#guard disp "y/x where x*y^2 = 1" == some "-2*y"
-- a singular genus-1 curve (decided since §29.15)
#guard (run "1/y where y^2 = x^2*(x^3+1)").verdict == "integral"
-- the short notes (the lead, 2026-12-21): where it is proved, along each real branch; no logarithm, so no log wording
#guard ((run "y where y^5 + y = x").holds ==
  C7a.intShort "on (−∞, ∞), along each real branch y of y⁵ + y = x" true false)
-- the integral's clause after the formula (the main session's headline, unchanged)
#guard (run "y where y^5 + y = x").route == "runC7a"
-- RootOf: proved, not printed, with the hint
#guard (let o := run "1/RootOf(y^2 - x^2*(x+1))"
  o.verdict == "notAnswered" && o.kind == "unsupported" && o.plainReason == some C7a.rootOfNotPrinted)

/-! ## The checks, and their negative controls -/

open C7a C7aPrint Risch.GC

def src (s : String) : Src := (parseRaw s).toOption.get!
-- y² = x: F = y² − x
def Fsq : List PQ := [-(CompPoly.CPolynomial.X), 0, 1]
def fibSq := fibreAt Fsq
def fibSqF := fibF Fsq
-- y⁵ + y − x
def Fbr : List PQ := [-(CompPoly.CPolynomial.X), 1, 0, 0, 0, 1]

-- honest: ∫ y dx on y² = x is (2/3)·x·y, along both branches y = ±√x
#guard branchCheck "(2/3)*x*y" (src "y") fibSq fibSqF
#guard displayOkXY "(2/3)*x*y" "(2/3)*x*y" fibSq fibSqF
-- forgery: right on y > 0 and wrong on y < 0 (evidence on one branch only)
#guard !branchCheck "(2/3)*x*abs(y)" (src "y") fibSq fibSqF
-- a wrong coefficient; a constant multiple
#guard !branchCheck "(1/2)*x*y" (src "y") fibSq fibSqF
#guard !branchCheck "(5/6)*x*y - (1/4)*y^2" (src "y") (fibreAt Fbr) (fibF Fbr)
#guard branchCheck "(5/6)*x*y - (1/3)*y^2" (src "y") (fibreAt Fbr) (fibF Fbr)
#guard !branchCheck "2*((5/6)*x*y - (1/3)*y^2)" (src "y") (fibreAt Fbr) (fibF Fbr)
-- the round trip rejects a different exact form
#guard !displayOkXY "(2/3)*x*y" "(2/3)*x*y + y" fibSq fibSqF
-- §29.17b: a wrong but smooth exact form fails (not skipped), even when it is off by only 10⁻⁶·x
#guard (let r := displayClassify "(2/3)*x*y" "(2/3)*x*y + y" fibSq fibSqF; !r.2.1.isEmpty && r.2.2.isEmpty)
#guard (let r := displayClassify "(2/3)*x*y" "(2/3)*x*y + (1/1000000)*x" fibSq fibSqF; !r.2.1.isEmpty && r.2.2.isEmpty)
/-! ### §29.17b: points ill-conditioned in doubles are skipped; with fewer than six accepted, nothing passes

`noise` is `0` exactly, but in doubles it is rounding noise of order `1` (`(x + 10⁸)²` is near `10¹⁶`, whose last
place is `2`) that changes with `x` at the scale `10⁻⁸`: a formula with it added is right, and ill-conditioned at every
point: nothing is accepted, nearly every point is skipped, and the formula is not printed (the lead, 2026-12-21: the
negative control of step 2, for step 1's two checks). Noise can look well-conditioned at a point by chance (here at
`x = 1.73` for the branch check, `1.36` for the round trip); such a point then fails, which only rejects more. -/
def noise : String := "((x + 100000000)^2 - 10000000000000000 - 200000000*x - x^2)"
#guard (let r := branchClassify s!"(2/3)*x*y + {noise}" (src "y") fibSq fibSqF
  r.1.isEmpty && r.2.2.length ≥ 30)
#guard !branchCheck s!"(2/3)*x*y + {noise}" (src "y") fibSq fibSqF
#guard (let r := displayClassify "(2/3)*x*y" s!"(2/3)*x*y + {noise}" fibSq fibSqF
  r.1.isEmpty && r.2.2.length ≥ 30)
#guard !displayOkXY "(2/3)*x*y" s!"(2/3)*x*y + {noise}" fibSq fibSqF
-- the honest checks accept at least six points, spread (not just three)
#guard (let r := branchClassify "(2/3)*x*y" (src "y") fibSq fibSqF; r.1.length ≥ minGood && r.2.1.isEmpty)
#guard (let r := displayClassify "(2/3)*x*y" "(2/3)*x*y" fibSq fibSqF; r.1.length ≥ minGood && r.2.2.isEmpty)
-- too few accepted points: the honest formula (right on both branches) on a curve whose only sample is x = 0.08
-- (y² = 1/100 − x², radius 0.1) passes no check
def Fsmall : List PQ := [CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C (1/100), 0, 1]
#guard (branchPoints (fibreAt Fsmall)).length == 2
#guard !branchCheck "(1/2)*(x*y + (1/100)*arctan(x/y))" (src "y") (fibreAt Fsmall) (fibF Fsmall)
-- no real points: y² = −x² − 1 has none, so nothing is checked and nothing passes
#guard (branchPoints (fibreAt [CompPoly.CPolynomial.X ^ 2 + 1, 0, 1])).isEmpty
#guard !branchCheck "x*y" (src "y") (fibreAt [CompPoly.CPolynomial.X ^ 2 + 1, 0, 1]) (fibF [CompPoly.CPolynomial.X ^ 2 + 1, 0, 1])
-- both branches of y² = x are sampled (positive x: two points each)
#guard (branchPoints fibSq).length == 2 * (C7aPrint.branchSamples.filter (· > 0)).length
-- the placeholder is never printed
#guard !((disp "y where y^5 + y = x").getD "").contains '7'

end Risch.Tool.TestC7aTypedPrint
