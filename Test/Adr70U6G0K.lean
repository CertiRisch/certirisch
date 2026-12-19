import Tool.Run
import Tool.Prod.G0K

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the `g0k` producer ported to Lean

The Lean producer `Risch.Tool.Prod.g0k` (untrusted) with ADR 0017's router `routeExpr2`: its offers go through the
signed-off checks inside the route (`rischG0K`: `checkParamK`, `checkSrcK`, `checkIntegral` over `ℚ(√d)`). Inputs from
its corpus (`corpus/route2_g0k_results.json`): the point at infinity over `ℚ(i)`, a rational pole's point (`d = 35`,
the family that was slow before the candidate order changed, §14.10), and a field from infinity with `d > 0`.
**Negative controls:** a forged parametrization (`X` perturbed) fails `checkParamK`; a forged integral certificate
(`v + t`, so `v′` gains `1`: a false identity, not `v + 1`, which is still a valid certificate) fails `checkIntegral`,
and `rischG0K` refuses it; the honest offer passes both.
-/

open Risch Risch.Tool Risch.Route Risch.G0K

namespace Risch.Tool.TestU6G0K

def pr : Producers := ⟨Prod.g0, Prod.sub, fun _ => none⟩
def pr2 : Producers2 := ⟨Prod.g0k, fun _ => none, fun _ => none, fun _ => none⟩

def tag {e : Risch.Build.Expr} : Routed2 e → String
  | .g0k _ _ _ o r => match r with
    | .integral .. => s!"g0k integral d={o.d}"
    | .refused _ => "g0k refused"
  | .base _ => "base"
  | _ => "other"

def routed (s : String) : String := match read s with
  | .ok l => tag (routeExpr2 pr pr2 l.expr)
  | .error _ => "read error"

#guard routed "sqrt(-4*x^2 - 9)" == "g0k integral d=-1"
#guard routed "x^3*sqrt(-4*x^2-9)" == "g0k integral d=-1"
#guard routed "1/(x*sqrt(3*x^2+7))" == "g0k integral d=7"
#guard routed "(5 - x)/((2*x + 3)^2*sqrt(3*x^2 + 2))" == "g0k integral d=35"
#guard routed "(5 - x)*(3*x^2 + 2)^(5/2)/(2*x + 3)^11" == "g0k integral d=35"
-- without the producer the same input is not routed: the producer is what answers
#guard (match read "sqrt(-4*x^2 - 9)" with
  | .ok l => tag (routeExpr2 pr ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩ l.expr)
  | .error _ => "") == "base"
-- conservativity: a conic with a rational point keeps g0's answer (routeExpr's, before G0K is tried), though the g0k
-- producer would make an offer there too (over ℚ(i), from infinity)
#guard routed "sqrt(1-x^2)" == "base"
#guard (match read "sqrt(1-x^2)" with
  | .ok l => ((toXY l.expr).bind Prod.g0k).isSome
  | .error _ => false)

def problem (s : String) : Option XYProblem := match read s with
  | .ok l => toXY l.expr
  | .error _ => none

-- negative controls: a forged X fails checkParamK; a forged certificate fails checkIntegral (and rischG0K refuses);
-- the honest offer passes
#guard (do
    let p ← problem "1/(x*sqrt(3*x^2+7))"
    let o ← Prod.g0k p
    let inp := p.toG0K o.s
    let ic ← o.w.integral
    let forgedX : G0KWitness (QF o.d) := { o.w with X := o.w.X + 1 }
    let forgedC : G0KWitness (QF o.d) := { o.w with integral := some { ic with v := ic.v + RatFn.ofPoly CompPoly.CPolynomial.X } }
    let honest := checkParamK inp o.w && checkSrcK inp o.w &&
      checkIntegral (show Frac (QF o.d) from gOfK inp o.w).1 ic
    let fX := checkParamK inp forgedX
    let fC := match forgedC.integral with
      | some c => checkIntegral (show Frac (QF o.d) from gOfK inp forgedC).1 c
      | none => true
    let refusedC := match rischG0K (fun _ => some forgedC) inp with
      | .refused .integralRejected => true
      | _ => false
    pure (honest && !fX && !fC && refusedC)) == some true

end Risch.Tool.TestU6G0K
