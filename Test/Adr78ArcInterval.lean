import Risch.Display.ArcInterval
import Tool.ArcRoute
import Tool.FinalClaim

/-! ADR 0078 §22, `checkArcIv`: the formulas the arcsin/arccos route produces, on their own interval, and wrong versions
(a wider interval, an empty or reversed one, a pole or a jump inside, a wrong formula). -/

open Risch.Printed Risch.Display Risch.Display.Atoms Risch.Analytic.ArcG0 Risch.Analytic.QI Risch.Tool Risch.Tool.ArcRoute
  Risch.Tool.QIRoute

def tr (s : String) : DExpr := (FinalClaim.readOne "x" [] s).getD .y

/-- `f` typed, `P` the formula, on `(p, q)`: with the route's own evidence. -/
def chk (f P : String) (p q : ℚ) : Bool := Id.run do
  let (e, P) := (tr f, tr P)
  match pick (arcs e) with
  | some (α, β, k) =>
    let (u, w) := (uAff α β, wAff α β k)
    return (wQ ⟨fwd u w P, []⟩ (gOf u w e)).any fun wq => checkArcIv α β k e P wq p q
  | none => return false

-- accepted on the interval the route prints
#guard chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" (-1) 1
#guard chk "arccos(x)" "x*arccos(x)-sqrt(1-x^2)" (-1) 1
#guard chk "arccos(2*x+1)" "((1/2)*(1+2*x))*arccos(2*x+1)-(1/2)*sqrt(1-(2*x+1)^2)" (-1) 0
#guard chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" (-1/2) (1/3)   -- a part of it
-- refused: wider by any amount, on either side
#guard !chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" (-1) (1 + 1/10^30)
#guard !chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" (-1 - 1/10^30) 1
-- refused: empty or reversed
#guard !chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" 0 0
#guard !chk "arcsin(x)" "sqrt(1-x^2)+x*arcsin(x)" 1 (-1)
-- refused: a wrong formula
#guard !chk "arcsin(x)" "2*sqrt(1-x^2)+x*arcsin(x)" (-1) 1
-- a pole inside: refused on the whole, accepted beside it (`-1/x`, and `∛2·10⁻⁶`, the false sentence of `realZeros`)
#guard !chk "arcsin(x)+1/x^2" "sqrt(1-x^2)+x*arcsin(x)-1/x" (-1) 1
#guard chk "arcsin(x)+1/x^2" "sqrt(1-x^2)+x*arcsin(x)-1/x" 0 1
#guard !chk "arcsin(x)-(4*x^3-2/10^18)/(x^4-2*x/10^18)^2" "sqrt(1-x^2)+x*arcsin(x)+1/(x^4-2*x/10^18)" 0 1
#guard chk "arcsin(x)-(4*x^3-2/10^18)/(x^4-2*x/10^18)^2" "sqrt(1-x^2)+x*arcsin(x)+1/(x^4-2*x/10^18)" (2/10^6) 1
#guard !chk "arcsin(x)-(4*x^3-2/10^18)/(x^4-2*x/10^18)^2" "sqrt(1-x^2)+x*arcsin(x)+1/(x^4-2*x/10^18)" (1/10^6) 1
-- a root as a divisor: positive on the interval, not beyond it
#guard chk "arcsin(x)/sqrt(1-x^2)" "(1/2)*arcsin(x)^2" (-1) 1
#guard !chk "arcsin(x)/sqrt(1-x^2)" "arcsin(x)^2" (-1) 1
#guard !defIv (-1) (1 + 1/10^30) (tr "1/sqrt(1-x^2)") && !defIv (-1) 1 (tr "1/sqrt(x^2-1/4)")
-- the ends alone
#guard arcEnds (-2) 1 0 1 && !arcEnds (-2) 1 0 (1 + 1/10^30) && !arcEnds 0 1 0 1 && arcEnds 0 0 5 6
-- a removed point of the integrand (`x/x`), which the value does not show
#guard !defIv (-1) 1 (tr "x/x") && defIv 0 1 (tr "x/x")

#print axioms checkArcIv_sound
