import Tool.Run

/-!
# ADR 0070 §20.1: the bounded display polish, each rewrite checked

- conventional radicals: `(1/√3)`, `(√2/4)`, arctangent arguments with integer coefficients over `√d`;
- cosh and sinh for hyperbolic integrands, kept only when the printed text passes the library's closure check
  (`Answer.closure`), so the answer still says "Proved in Lean (--details for the theorem)".

**Negative controls:** the closure check refuses a wrong hyperbolic text (`sinh(x)` as an antiderivative of
`sinh x`); an exp-written integrand is not rewritten into hyperbolic form (the rewrite is for hyperbolic inputs only).
-/

open Risch.Tool Risch.Build

namespace Risch.Tool.TestShape

def r (s : String) : Outcome := run s

#guard (r "1/(x^3+1)").display = some "(1/3)*log|x + 1| - (1/6)*log(x^2 - x + 1) + (1/sqrt(3))*arctan((2*x - 1)/sqrt(3))"
#guard (r "1/(x^2-2)").display = some "(sqrt(2)/4)*log|(x - sqrt(2))/(x + sqrt(2))|"
#guard (r "x/(x^2+2*x+5)").display = some "(1/2)*log(x^2 + 2*x + 5) - (1/2)*arctan((x + 1)/2)"
-- hyperbolic: rewritten, and re-checked
#guard (r "sinh(x)").display = some "cosh(x)"
#guard (r "sinh(x)").checked
#guard (r "x*sinh(x)").display = some "x*cosh(x) - sinh(x)"
#guard (r "cosh(x)^2").display = some "(1/4)*sinh(2*x) + (1/2)*x"
#guard (r "cosh(x)^2").notes.contains Explain.provedShort
-- controls
def sinhE : Expr := match read "sinh(x)" with | .ok l => l.expr | .error _ => .x
#guard (closure sinhE "cosh(x)").isSome
#guard (closure sinhE "sinh(x)").isNone
#guard !(((r "(exp(x) - exp(-x))/2").display.getD "").splitOn "cosh").length > 1

end Risch.Tool.TestShape
