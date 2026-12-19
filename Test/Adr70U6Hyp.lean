import Tool.Run
import Tool.Prod.HypK

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the Hyp family's producers ported to Lean

`hyp` (ADR 0011's stage 2a), `hypB` (ADR 0013's log certificates over `ℚ`) and `hypK` (ADR 0015's, over `ℚ(√d)`),
untrusted, with the routers `routeExpr` / `routeExpr2`: their offers go through the signed-off checks (`rischHyp`,
`rischHypB`, `rischHypK`). Inputs from their corpora (`corpus/route_hyp_results.json`, `route2_hypB_results.json`,
`route2_hypK_results.json`): `integral` and `notElementary` for stage 2a, `integralLog` (the Pell path and the
general path) and `notElementaryLog` for `hypB`, `integralLogK` over `ℚ(√2)` (a residue at infinity only: the
equations at infinity reach negative powers of `x`, §14.10) and `ℚ(i)` for `hypK`.
**Negative controls:** a forged Hermite part (stage 2a), a forged log coefficient (`hypB`) and a forged algebraic part
(`hypK`) are rejected by the runs; the honest offers pass.
-/

open Risch Risch.Tool Risch.Route Risch.Hyp Risch.HypK

namespace Risch.Tool.TestU6Hyp

def pr : Producers := ⟨Prod.g0, Prod.sub, Prod.hyp⟩
def pr2 : Producers2 := ⟨Prod.g0k, Prod.hypB, Prod.hypK, fun _ => none⟩

def tag1 {e : Risch.Build.Expr} : Routed e → String
  | .hyp _ _ _ _ _ h => match h with
    | .integral .. => "hyp integral" | .notElementary .. => "hyp notElementary" | .refused _ => "hyp refused"
  | _ => "other"

def tag2 {e : Risch.Build.Expr} : Routed2 e → String
  | .base r => tag1 r
  | .hypB _ _ _ _ _ h => match h with
    | .integralLog .. => "hypB integralLog" | .notElementaryLog .. => "hypB notElementaryLog" | _ => "hypB other"
  | .hypK _ _ _ _ _ o h => match h with
    | .integralLogK .. => s!"hypK integralLogK d={o.d}" | _ => "hypK other"
  | _ => "other"

def routed (s : String) : String := match read s with
  | .ok l => tag2 (routeExpr2 pr pr2 l.expr)
  | .error _ => "read error"

#guard routed "x^11/sqrt(x^3 + 1)" == "hyp integral"
#guard routed "1/sqrt(x^3 + 1)" == "hyp notElementary"
#guard routed "1/(x^17*sqrt(x^8 + 1))" == "hypB integralLog"
#guard routed "x*sqrt(2*x^4 + 3)" == "hypK integralLogK d=2"
#guard routed "x^9/(1 - x^4)^(3/2)" == "hypK integralLogK d=-1"
-- without the producers the same inputs are not routed
#guard (match read "1/sqrt(x^3 + 1)" with
  | .ok l => tag2 (routeExpr2 ⟨Prod.g0, Prod.sub, fun _ => none⟩ ⟨fun _ => none, fun _ => none, fun _ => none,
      fun _ => none⟩ l.expr)
  | .error _ => "") == "other"

def problem (s : String) : Option XYProblem := match read s with
  | .ok l => toXY l.expr
  | .error _ => none

-- negative control, stage 2a: a forged Hermite part (h + 1) is rejected; the honest certificate passes
#guard (do
    let p ← problem "x^11/sqrt(x^3 + 1)"
    let (st, c) ← Prod.hyp p
    let inp := p.toHyp st
    let ok := match rischHyp (fun _ => some c) inp with | .integral .. => true | _ => false
    let bad := match rischHyp (fun _ => some { c with h := c.h + 1 }) inp with | .refused _ => true | _ => false
    pure (ok && bad)) == some true

-- negative control, hypB: the log coefficient doubled fails checkLog; the honest one passes
#guard (do
    let p ← problem "1/(x^17*sqrt(x^8 + 1))"
    let (st, _, cl) ← Prod.hypB p
    let inp := p.toHyp st
    let forged : HypLogCert := { cl with logs := cl.logs.map fun l => { l with c := 2 * l.c } }
    pure (checkLog inp cl && !checkLog inp forged)) == some true

-- negative control, hypK: the algebraic part w + x fails checkLogK; the honest one passes
#guard (do
    let p ← problem "x*sqrt(2*x^4 + 3)"
    let (st, o) ← Prod.hypK p
    let inp := p.toHyp st
    let forged : HypLogCertK (QF o.d) := { o.c with w := o.c.w + LvlK.x 0 }
    pure (checkLogK inp o.c && !checkLogK inp forged)) == some true

end Risch.Tool.TestU6Hyp
