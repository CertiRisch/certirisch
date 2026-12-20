import Risch

/-!
# ADR 0065 C6c-7's statements (signed off by the lead, 2026-12-20), machine-checked against the repository

The headline T `completeOn_MC` (the signed draft v1's text, ADR 0065 §28.33), proved by the repository lemma of the same
name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr65Statements.lean`), and
the bodies of D1 `integrateMCc` and D2 `integrateMC` pinned by `rfl`. If a repository statement or body drifts from its
text, this file stops compiling. Negative control: `scripts/test_adr65c6c7_statements.py`. Docstrings are not
compared. Its own file and script (the lead, 2026-12-20), so that it runs in gates while `Test/Adr65Statements.lean` is
split by stage.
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


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2


/-! ## ADR 0065 C6c-7 (§28.33): the run `integrateMC` and the headline, built (signed off by the lead, 2026-12-20)

The headline T `completeOn_MC` (the signed draft v1's text, verbatim; the only statement pinned at C6c-7, §28.12), and
the bodies of D1 `integrateMCc` and D2 `integrateMC` (`rfl` against the signed draft v1's bodies, verbatim; the
body-pinning rule, §18.17): they fix the dispatch (milestone 3, then milestone 4, then class C's run by genus). -/

section C6c7
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open Risch.GC.C6c7 (integrateMC integrateMCc)

-- C6c-7 T (the signed draft v1's text, `Draft.lean` line 100)
theorem completeOn_MC : CompleteOn2 SC integrateMC := by
  exact _root_.Risch.GC.C6c7.completeOn_MC

example : type_of% @completeOn_MC = type_of% @_root_.Risch.GC.C6c7.completeOn_MC := rfl
#same_binders completeOn_MC _root_.Risch.GC.C6c7.completeOn_MC

-- C6c-7 D1 (`Draft.lean` line 48)
example : @_root_.Risch.GC.C6c7.integrateMCc = fun (inp : AlgInput) =>
  ((if genusMC inp = 0 then integrateMC0 inp else Risch.GC.C6c.D5.integrateMC1 inp) : AlgResult2 inp) := rfl

-- C6c-7 D2 (`Draft.lean` line 53)
example : @_root_.Risch.GC.C6c7.integrateMC = fun (inp : AlgInput) =>
  ((match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => integrateMCc inp
    | r => r
  | r => r) : AlgResult2 inp) := rfl

end C6c7

end Adr65Check
