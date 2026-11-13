import Risch

/-!
# ADR 0022's signed-off statements, machine-checked against the repository

The statements of ADR 0022 (signed off 2026-11-12 as draft v5, Appendix A) proved so far: S1
(`routeTrig_eq`), stage S1. Each copy is the signed-off text, proved by the
repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADRs 0020 and 0023). If a repository statement drifts from its
signed-off text, this file stops compiling. The file grows with each stage. Negative control:
`scripts/test_adr22_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

namespace Risch.Trig.Adr22Statements

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route

/-- **S1 (provenance).** `routeTrig`'s answer is `routeExpr2`'s on the computed `e_t`. -/
theorem routeTrig_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict = (routeExpr2 pr pr2 p.et).verdict :=
  _root_.Risch.Trig.routeTrig_eq pr pr2 e p hp

example : type_of% @routeTrig_eq = type_of% @_root_.Risch.Trig.routeTrig_eq := rfl
#same_binders routeTrig_eq _root_.Risch.Trig.routeTrig_eq

end Risch.Trig.Adr22Statements
