import Tool.AtomsProd
import Tool.ToDExpr

/-!
# The producer and `byA` together (ADR 0078)

Typed text to trees (`ToDExpr.ofSrc`), the producer's evidence, the bundled check. A right formula is accepted; the same
formula with one change is refused, both with fresh evidence and with the right formula's own evidence.
-/

namespace Risch.Tool.TestAdr78Prod
open Risch.Printed Risch.Display Risch.Display.Atoms

def rd (s : String) : Option DExpr := (parse s).toOption.bind (ToDExpr.ofSrc "x")
def tree (d f : DExpr) : Bool := (Prod.certify d f).any (Proved.byA ⟨d, []⟩ f)
/-- integrand, formula: accepted? -/
def ok (f d : String) : Bool := match rd f, rd d with | some f, some d => tree d f | _, _ => false
/-- the formula `d'` with the evidence of `d` -/
def swapped (f d d' : String) : Option Bool := do
  let f ← rd f; let d ← rd d; let d' ← rd d'
  let e ← Prod.certify d f
  if Proved.byA ⟨d, []⟩ f e then some (Proved.byA ⟨d', []⟩ f e) else none

#guard ok "x*exp(x)" "(x - 1)*exp(x)"
#guard ok "sqrt(1 - x^2)" "(1/2)*x*sqrt(1 - x^2) + (1/2)*arcsin(x)"
#guard ok "tan(x)" "-log(abs(cos(x)))"
#guard ok "1/(x*log(x))" "log(abs(log(x)))"
#guard ok "x^(4/2)" "x^3/3"
#guard ok "1/sin(x)" "log(abs(tan(x/2)))"
#guard !ok "x*exp(x)" "(x + 1)*exp(x)"
#guard !ok "sqrt(1 - x^2)" "(1/2)*x*sqrt(1 - x^2) - (1/2)*arcsin(x)"
#guard !ok "tan(x)" "log(abs(cos(x)))"
#guard !ok "abs(x)" "x^2/2"
#guard !ok "x" "x^2/2 + floor(x)"
#guard swapped "x*exp(x)" "(x - 1)*exp(x)" "(x + 1)*exp(x)" == some false
#guard swapped "tan(x)" "-log(abs(cos(x)))" "log(abs(cos(x)))" == some false
-- sums in another order in the integrand and the formula, also with the root as `e^(q·log u)` (the tool's ASCII text)
#guard ok "x/sqrt(1+x^2)" "sqrt(x^2+1)"
#guard ok "x/sqrt(1+x^2)" "exp((1/2)*log(x^2+1))"
#guard ok "(1/3)*(1+x)^(-2/3)" "exp((1/3)*log(x+1))"
#guard ok "(7/2)*(1+x)^(5/2)" "exp((7/2)*log(x+1))"
#guard ok "2*x*exp(1+x^2)" "exp(x^2+1)" && ok "2*x*exp(x^2+1)" "exp(1+x^2)"
#guard ok "1/(3+x^2)" "arctan(x/exp((1/2)*log(3)))/exp((1/2)*log(3))"
#guard ok "1/(x*(x+1)^(2/3))" "log(1*exp((1/3)*log(x + 1)) - 1) - (1/2)*log((1*exp((1/3)*log(x + 1)))^2 + 1*exp((1/3)*log(x + 1)) + 1) - exp((1/2)*log(3))*arctan((2*(1*exp((1/3)*log(x + 1))) + 1)/exp((1/2)*log(3)))"
#guard !ok "1/(3+x^2)" "arctan(x/exp((1/2)*log(3)))/exp((1/2)*log(2))"
#guard !ok "x/sqrt(1+x^2)" "exp((1/2)*log(x^2+2))"
#guard !ok "x/sqrt(1+x^2)" "exp((-1/2)*log(x^2+1))"
#guard !ok "2*x*exp(1+x^2)" "exp(x^2+2)"
-- a parameter: ∫ e^(a·x) = e^(a·x)/a; the formula without its divisor is refused
def ea : DExpr := .exp (.mul (.param 0) .x)
#guard tree (.mul ea (.inv (.param 0))) ea
#guard !tree ea ea

end Risch.Tool.TestAdr78Prod
