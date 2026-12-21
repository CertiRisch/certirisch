import Tool.Run

/-!
# ADR 0065 §29.17: sums over the roots of `μ` on a typed curve (`r where F = 0`; the lead, 2026-12-21)

A typed curve's answer whose blocks have `μ` of degree 3 or more is printed as `Σ_{P(α) = 0} (C(α))*log(U(α))` in `x`
and `y` (`C7a.printTypedWithSums`), after `C7aRootSum.checkXY`: along each real branch of the curve (Sturm-isolated, followed
by Newton's method), the derivative of the printed text, summed over the complex roots of `P`, against the integrand,
with at least `minGood` (6) accepted points spread over the defined ones in `x` (`spreadOk`).
- **Printed:** the typed forms of 1.2.1.2:1106 (`y³ = 27x² + 4`) and 1.1.2.3:247 (`y³ = 1 − x²`).
- **Negative controls (rules 9, 9b),** each near the honest 1106 sum: a wrong coefficient (`α/4`), a wrong polynomial
  (`431α³ − 1`), `y` replaced by `−y` in the argument, the honest sum against a different integrand (`1/((3x + 2)·y²)`),
  and a wrong sum (coefficient `10¹²·α`) skipped at every point (none accepted, none failed), so only the count
  rejects it.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestC7aRootSumTyped

def srcOf (s : String) : Src := ((parseRaw s).toOption).getD (.num "0")
def curveOf (s : String) : List (Poly ℚ) :=
  (((parseRaw s).toOption.bind (C7a.toXYE false)).bind C7a.curveOfXY?).getD []
def chkXY (disp integrand curve : String) : Bool :=
  let F := curveOf curve
  C7aRootSum.checkXY disp (srcOf integrand) (C7a.fibreAt F) (C7a.fibF F)

def c1106 := "y^3 - 27*x^2 - 4"
def i1106 := "1/((3*x + 2)*y)"
def s1106 := "Σ_{432*α^3 - 1 = 0} ((1/3)*α)*log((108*α^2*x - 72*α^2 + y)/((2/3) + x))"

#guard (curveOf c1106).length == 4
#guard chkXY s1106 i1106 c1106
#guard !chkXY "Σ_{432*α^3 - 1 = 0} ((1/4)*α)*log((108*α^2*x - 72*α^2 + y)/((2/3) + x))" i1106 c1106
#guard !chkXY "Σ_{431*α^3 - 1 = 0} ((1/3)*α)*log((108*α^2*x - 72*α^2 + y)/((2/3) + x))" i1106 c1106
#guard !chkXY "Σ_{432*α^3 - 1 = 0} ((1/3)*α)*log((108*α^2*x - 72*α^2 - y)/((2/3) + x))" i1106 c1106
#guard !chkXY s1106 "1/((3*x + 2)*y^2)" c1106
-- skipped at every point, none failed: only the count rejects it
def wild := "Σ_{432*α^3 - 1 = 0} ((1000000000000)*α)*log((108*α^2*x - 72*α^2 + y)/((2/3) + x))"
#guard (let F := curveOf c1106
  match C7aRootSum.classifyXY wild (srcOf i1106) (C7a.fibreAt F) (C7a.fibF F) with
  | some (g, b, sk) => g.isEmpty && b.isEmpty && sk.length ≥ 6 | none => false)
#guard !chkXY wild i1106 c1106

def disp (s : String) : Option String := (run s).display

-- printed through the tool
#guard disp "1/((3*x + 2)*y) where y^3 = 27*x^2 + 4" == some s1106
#guard (let o := run "(3 - x)/(y*(x^2 + 3)) where y^3 = 1 - x^2"
  o.verdict == "integral" && (o.display.getD "").startsWith "Σ_{4*α^3 - 1 = 0} ((1/3)*α)*log(" &&
  o.notes.any (·.startsWith "Σ runs over the 3 roots α of 4α³ − 1 = 0 (1 real and 2 complex"))

end Risch.Tool.TestC7aRootSumTyped
