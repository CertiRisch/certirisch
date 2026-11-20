import Risch.Route.Run4
import Risch.Super.Defs
import Risch.Super.Sound

open Risch Risch.Build Risch.G0 Risch.Hyp Risch.Super Risch.NLM Risch.Route

local notation "X" => Lvl.x 0
abbrev E := Risch.Build.Expr
def rt (c : ℚ) (A : E) : E := .exp (.mul (.rat c) (.log A))
def u : E := .add .x (.exp .x)
/-- `R_exp_1226`: `(eˣ + 1)/√(x + eˣ)` (Test/NLMChecks.lean). -/
def g1226 : E := .mul (.add (.exp .x) (.rat 1)) (.zpow (rt (1/2) u) (-1))
def g1226x : E := .add .x g1226

/-- G0X's answer: verdict, `c₀`, and whether the rational remainder `w` is `0`. -/
def g0xW (e : E) : String :=
  match runG0X e with
  | .integral _ _ _ c₀ w => s!"integral c0={c₀} w=0? {decide (w = 0)} w=x? {decide (w = X)}"
  | r => r.verdict

#eval g0xW g1226
#eval g0xW g1226x
/-- And through the router `routeExpr4` (empty producers). -/
def r4 (e : E) : String :=
  match routeExpr4 ⟨fun _ => none, fun _ => none, fun _ => none⟩
      ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩ e with
  | .g0x (.integral _ _ _ _ w) => s!"g0x integral, w=0? {decide (w = 0)}"
  | .g0x r => "g0x " ++ r.verdict
  | .base _ => "base"
#eval r4 g1226
#eval r4 g1226x

/-- Super: Rubi 1.3.2:1691 `(3 + x)/(x² + 6x)^{1/3}` (Test/SupPath.lean), certificate verbatim;
and `x + ` it (the same certificate: components `k ≥ 1` unchanged). -/
def sT : Lvl 0 := (1 : Lvl 0) * X ^ 2 + (6 : Lvl 0) * X ^ 1
def sSrc : XYExpr := .mul (.mul (.add (.rat 3) (.pow .x 1)) (.inv (.add (.mul (.rat 6) (.pow .x 1)) (.pow .x 2)))) (.pow .y 2)
def sCert : SupCert := ⟨(-1/9 : Lvl 0), ((1/18 : Lvl 0) * X ^ 1 + (1/6 : Lvl 0)),
  [⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol ((3/4 : Lvl 0))⟩]⟩
def sup (s : XYExpr) : String :=
  let inp : SupInput := ⟨3, sT, s, (toS 3 sT s).getD []⟩
  match rischSup (fun _ => some sCert) inp with
  | .integral .. => s!"integral, a0=0? {decide (inp.a.getD 0 0 = 0)} a0=x? {decide (inp.a.getD 0 0 = X)}"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"
#eval sup sSrc
#eval sup (.add .x sSrc)
