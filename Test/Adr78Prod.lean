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

/-! ### Products of two powers or exponentials (the lead, 2026-12-24)

`x^(n + 1) = x^n·x` and `e^((a + b)x) = e^(ax)·e^(bx)`: the certificate's rule `exps` takes a product, the search tries
two atoms. `x^n` is read as `e^(n·log x)`. Each wrong version is refused, with fresh evidence and with the right formula's. -/

def rdP (s : String) : Option DExpr := (parse s).toOption.bind (ToDExpr.ofSrcP "x" none ["a", "b", "n"])
def okP (f d : String) : Bool := match rdP f, rdP d with | some f, some d => tree d f | _, _ => false
def swappedP (f d d' : String) : Option Bool := do
  let f ← rdP f; let d ← rdP d; let d' ← rdP d'
  let e ← Prod.certify d f
  if Proved.byA ⟨d, []⟩ f e then some (Proved.byA ⟨d', []⟩ f e) else none

#guard okP "exp(n*log(x))" "exp((n + 1)*log(x))/(n + 1)"
#guard okP "exp((n + 2)*log(x))" "exp((n + 3)*log(x))/(n + 3)"
#guard okP "x*exp(n*log(x))" "exp((n + 2)*log(x))/(n + 2)"
#guard okP "exp(a*x)*exp(b*x)" "exp((a + b)*x)/(a + b)"
#guard okP "exp(a*x)*exp(b*x)" "exp(a*x + b*x)/(a + b)"
#guard okP "(exp(2*x) + exp(-2*x))/(exp(2*x) - exp(-2*x))" "(1/2)*log(abs(exp(2*x)^2 - 1)) - x"
-- the wrong versions read, and are refused
#guard (rdP "exp((n + 1)*log(x))/n").isSome && !okP "exp(n*log(x))" "exp((n + 1)*log(x))/n"
#guard !okP "exp(n*log(x))" "exp((n + 2)*log(x))/(n + 1)"
#guard !okP "exp((n + 2)*log(x))" "exp((n + 3)*log(x))/(n + 2)"
#guard !okP "x*exp(n*log(x))" "exp((n + 1)*log(x))/(n + 1)"
#guard !okP "exp(a*x)*exp(b*x)" "exp((a + b)*x)/(a - b)"
#guard !okP "exp(a*x)*exp(b*x)" "exp((a - b)*x)/(a + b)"
#guard !okP "(exp(2*x) + exp(-2*x))/(exp(2*x) - exp(-2*x))" "log(abs(exp(2*x)^2 - 1)) - x"
#guard swappedP "exp(n*log(x))" "exp((n + 1)*log(x))/(n + 1)" "exp((n + 1)*log(x))/n" == some false
#guard swappedP "exp(n*log(x))" "exp((n + 1)*log(x))/(n + 1)" "exp((n + 2)*log(x))/(n + 1)" == some false
#guard swappedP "exp((n + 2)*log(x))" "exp((n + 3)*log(x))/(n + 3)" "exp((n + 3)*log(x))/(n + 2)" == some false
#guard swappedP "x*exp(n*log(x))" "exp((n + 2)*log(x))/(n + 2)" "exp((n + 1)*log(x))/(n + 1)" == some false
#guard swappedP "exp(a*x)*exp(b*x)" "exp((a + b)*x)/(a + b)" "exp((a + b)*x)/(a - b)" == some false
#guard swappedP "(exp(2*x) + exp(-2*x))/(exp(2*x) - exp(-2*x))" "(1/2)*log(abs(exp(2*x)^2 - 1)) - x" "log(abs(exp(2*x)^2 - 1)) - x" == some false

end Risch.Tool.TestAdr78Prod
