import Tool.Run
import Tool.Prod.G0

/-!
# ADR 0070 U6 (§14.6, the middle way): the `g0` producer ported to Lean

The Lean producer `Risch.Tool.Prod.g0` (untrusted) with ADR 0014's router `routeExpr`: its offers go through the
signed-off checks (`checkParam`, `checkSrc`). The textbook benchmark's radical row: all 13 of its `g0` inputs routed
`integral` (T-q06, two roots, is `sq`'s); beyond it, a conic without a square leading coefficient (the rational-point
search), a cube root and two branch points. **Negative control:** a forged parametrization (the producer's `X`
perturbed) fails `checkParam`, so the route would reject it; the honest one passes.
-/

open Risch Risch.Tool Risch.Route Risch.G0

namespace Risch.Tool.TestU6G0

def tag {e : Risch.Build.Expr} : Routed e → String
  | .direct _ => "direct"
  | .g0 _ _ _ _ r => match r with
    | .answer _ _ _ (.integral _ _) => "g0 integral"
    | .answer _ _ _ .notElementary => "g0 notElementary"
    | _ => "g0 other"
  | .sub .. => "sub"
  | .hyp .. => "hyp"

def pr : Producers := ⟨Prod.g0, fun _ => none, fun _ => none⟩

def routed (s : String) : String := match read s with
  | .ok l => tag (routeExpr pr l.expr)
  | .error _ => "read error"

#guard ["sqrt(1-x^2)", "1/sqrt(x^2+1)", "x*sqrt(x+1)", "1/sqrt(1-x^2)", "x/sqrt(x^2+1)", "1/(x*sqrt(x^2-1))",
  "sqrt(x^2+1)", "1/sqrt(x^2-1)", "x*sqrt(1-x^2)", "1/(x^2*sqrt(1+x^2))", "sqrt(x)/(1+x)", "x^2/sqrt(1-x^2)",
  "1/(1+sqrt(x))"].all fun s => routed s == "g0 integral"
#guard ["1/sqrt(2-x^2)", "x*(x+1)^(1/3)", "((x-1)/(x+1))^(1/3)"].all fun s => routed s == "g0 integral"
-- without a producer the same input is not routed (the report): the producer is what answers
#guard (match read "sqrt(1-x^2)" with
  | .ok l => tag (routeExpr ⟨fun _ => none, fun _ => none, fun _ => none⟩ l.expr) | .error _ => "") == "direct"

-- negative control: a forged parametrization fails checkParam (the route's check); the honest one passes
def problem (s : String) : Option XYProblem := match read s with
  | .ok l => toXY l.expr
  | .error _ => none
#guard (do
    let p ← problem "1/sqrt(x^2+1)"
    let (st, c) ← Prod.g0 p
    let forged : ParamCert := ⟨c.X + 1, c.Y⟩
    pure (checkParam (p.toG0 st) c && !checkParam (p.toG0 st) forged)) == some true

end Risch.Tool.TestU6G0
