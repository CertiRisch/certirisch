import Tool.Run
import Tool.Prod.G0

/-!
# ADR 0070 U6 (§14.6, the middle way): the `sub` producer ported to Lean

The Lean producer `Risch.Tool.Prod.sub` (untrusted) with ADR 0014's router: its offers go through the signed-off
checks (`checkParamS`, `checkSrcS`). Radicands in `θ₀ = exp(q·x)` (R-exp-1192 among them) and in `log x` are routed
`integral`; without the producer, the same inputs get the run's report. **Negative control:** a forged parametrization
fails `checkParamS`.
-/

open Risch Risch.Tool Risch.Route Risch.G0

namespace Risch.Tool.TestU6Sub

def tag {e : Risch.Build.Expr} : Routed e → String
  | .direct _ => "direct"
  | .g0 .. => "g0"
  | .sub _ _ _ _ _ r => match r with
    | .answer _ _ _ (.integral _ _) => "sub integral"
    | .answer _ _ _ .notElementary => "sub notElementary"
    | _ => "sub other"
  | .hyp .. => "hyp"

def routedWith (pr : Producers) (s : String) : String := match read s with
  | .ok l => tag (routeExpr pr l.expr)
  | .error _ => "read error"

def inputs : List String := ["sqrt(9-exp(2*x))*exp(6*x)", "exp(x)*sqrt(exp(x)+1)", "exp(x)/sqrt(1-exp(2*x))",
  "sqrt(log(x))/x", "1/(x*sqrt(1+log(x)))", "sqrt(exp(x)+1)"]

#guard inputs.all fun s => routedWith ⟨Prod.g0, Prod.sub, fun _ => none⟩ s == "sub integral"
#guard inputs.all fun s => routedWith ⟨Prod.g0, fun _ => none, fun _ => none⟩ s == "direct"

-- n = 1 (the expPair route, no radical): the trivial parametrization (R-exp-1183, R-exp-1184)
#guard ["exp(3*x)/(exp(2*x) + 1)", "exp(3*x)/(exp(2*x) - 1)"].all fun s =>
  routedWith ⟨Prod.g0, Prod.sub, fun _ => none⟩ s == "sub integral"

-- negative control: a forged parametrization fails checkParamS; the honest one passes
#guard (do
    let l ← (read "exp(x)*sqrt(exp(x)+1)").toOption
    let p ← toXY l.expr
    let k ← match p.kind with | .sub k => some k | .g0 => none
    let (st, c) ← Prod.sub p
    let forged : ParamCert := ⟨c.X * 2, c.Y⟩
    pure (Sub.checkParamS (p.toSub k st) c && !Sub.checkParamS (p.toSub k st) forged)) == some true

end Risch.Tool.TestU6Sub
