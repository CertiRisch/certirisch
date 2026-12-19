import Tool.Run
import Tool.Prod.Sq

/-!
# ADR 0070 U6 (§14.6, the middle way): the `sq` producer ported to Lean

The Lean producer `Risch.Tool.Prod.sq` (untrusted) with ADR 0017's router `routeExpr2`: its offers go through the
signed-off checks (`checkSrcQ`, `checkIndep`, `checkAllComps`). The textbook's T-q06 and other products and sums of
square roots of polynomials of degree ≤ 2 are routed `integral`; a component of degree ≥ 3 (`√(x³+1)`) gets no offer
from it (the Hyp family's, Python for now). **Negative control:** a forged independence witness fails `checkIndep`.
-/

open Risch Risch.Tool Risch.Route Risch.Sqrt

namespace Risch.Tool.TestU6Sq

def tag2 {e : Risch.Build.Expr} : Routed2 e → String
  | .base _ => "base"
  | .sq _ _ _ r => match r with
    | .integral .. => "sq integral"
    | .notElementary .. => "sq notElementary"
    | .refused _ => "sq refused"
  | _ => "other"

def pr : Producers := ⟨Prod.g0, fun _ => none, fun _ => none⟩
def pr2 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, Prod.sq⟩

def routed (s : String) : String := match read s with
  | .ok l => tag2 (routeExpr2 pr pr2 l.expr)
  | .error _ => "read error"

#guard ["sqrt(x)/sqrt(1-x)", "sqrt(x) + sqrt(x+1)", "1/(sqrt(x)+sqrt(x+1))", "sqrt(x)*sqrt(x+1)",
  "x/(sqrt(x)*sqrt(x+2))"].all fun s => routed s == "sq integral"
-- a degree-3 component: no offer from the Lean producer
#guard routed "sqrt(x)+sqrt(x^3+1)" == "base"

-- negative control: a forged independence witness fails checkIndep; the honest one passes
#guard (do
    let l ← (read "sqrt(x)/sqrt(1-x)").toOption
    let p ← toXYk l.expr
    let (_, c) ← Prod.sq p
    let forged : IndepCert := ⟨c.indep.sq.map (fun (s, t) => (s + 1, t)), c.indep.cop⟩
    pure (checkIndep p.P c.indep && !checkIndep p.P forged)) == some true

end Risch.Tool.TestU6Sq
