import Risch

/-!
# ADR 0022's signed-off statements, machine-checked against the repository

The statements of ADR 0022 (signed off 2026-11-12 as draft v5, Appendix A) proved so far: S1
(`routeTrig_eq`) and S2 (`toTrig_sound`), stages S1–S2. Each copy is the signed-off text, proved by the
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

section S2
variable {L : Type u} [Field L] [Differential L]
open scoped Differential

/-- **S2 (the transfer: the front end's meaning).** In any `ExpLog` structure where `e` is defined
(`X′ = 1`, `σ` landing in the constants; no hypothesis on the constants, review N-1): with
`u = uOf σ S X q` (defined) and `t = tOf σ u`, we have `u ∉ {0, −1}`, `t′ = (q/2)(1 + t²) ≠ 0`,
`e_t` is defined at `t`, and `e = t′·e_t(t)`. -/
theorem toTrig_sound (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := uOf σ S X p.q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t :=
  _root_.Risch.Trig.toTrig_sound σ hσ S X hX e hdef p hp

end S2

example : type_of% @toTrig_sound.{u} = type_of% @_root_.Risch.Trig.toTrig_sound.{u} := rfl
#same_binders toTrig_sound _root_.Risch.Trig.toTrig_sound

end Risch.Trig.Adr22Statements
