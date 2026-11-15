import Risch

/-!
# ADR 0030's signed-off statements, machine-checked against the repository

The statements of ADR 0030 (signed off 2026-11-14 as draft v2, Appendix A) proved so far, each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020–0028). If
a repository statement drifts from its signed-off text, this file stops compiling. Negative
control: `scripts/test_adr30_statements.py`. Docstrings are not compared. Each later stage adds the
statements it proves, the same way.

Stage M2: L1 (`mwalk_agrees`).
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

namespace Risch.NonVac.Adr30Statements

open Risch Risch.Build Risch.NonVac
open scoped Differential

/-- **L1 (the walk's meaning; stage M2).** In every structure that agrees with the checked
state, `e` is defined, and its value is the checked value of its last position. -/
theorem mwalk_agrees {e : Expr} {c : MCert} {s : MSt} (h : modelCheckE e c = .ok s)
    {L : Type u} [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L) (hA : Agrees s S X φ z) :
    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=
  _root_.Risch.NonVac.mwalk_agrees h S X φ z hA

example : type_of% @mwalk_agrees.{u} = type_of% @_root_.Risch.NonVac.mwalk_agrees.{u} := rfl
#same_binders mwalk_agrees _root_.Risch.NonVac.mwalk_agrees

end Risch.NonVac.Adr30Statements
