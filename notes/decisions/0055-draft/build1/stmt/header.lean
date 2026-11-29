import Risch.TB.Free
import Risch.TB.Guard
import Risch.TB.Run1
import Risch.TB.Sound3
import Risch.TB.Spec2b
import Risch.TB.Ledger
import Risch.TB.Absorbed
import Risch.TB.Fuel
import Risch.TB.L17
import Risch.TB.S6Undef
import Risch.TB.S6Root
import Risch.TB.S8
import Risch.TB.Instance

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

open Lean Elab Command Meta in
/-- Fail unless two constants have the same type (`type_of% @a = type_of% @b := rfl`, with the
universe parameters identified in order: a `type_of%` comparison of universe-polymorphic constants
would elaborate them at distinct universe variables). -/
elab "#same_type " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let ia ← getConstInfo na
  let ib ← getConstInfo nb
  unless ia.levelParams.length == ib.levelParams.length do
    throwError "{a} and {b}: universe parameters differ in number"
  let tb := ib.type.instantiateLevelParams ib.levelParams (ia.levelParams.map Level.param)
  let ok ← liftTermElabM <| isDefEq ia.type tb
  unless ok do throwError "types differ:\n  {a}: {ia.type}\n  {b}: {tb}"

open Lean Elab Command Meta in
/-- Fail unless two inductive types (structures included) agree: the same parameters and indices,
the same type, and the same constructors (names' last components, binders' kinds and types), the
copy's own name read as the original's. -/
elab "#same_inductive " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let env ← getEnv
  let some (.inductInfo ia) := env.find? na | throwError "{a} is not an inductive type"
  let some (.inductInfo ib) := env.find? nb | throwError "{b} is not an inductive type"
  unless ia.numParams == ib.numParams && ia.numIndices == ib.numIndices &&
      ia.ctors.length == ib.ctors.length && ia.levelParams.length == ib.levelParams.length do
    throwError "{a} and {b}: parameters, indices or constructors differ in number"
  let ren (e : Expr) : Expr := e.replace fun t => match t with
    | .const n ls =>
      if n == na then some (.const nb ls)
      else match ia.ctors.idxOf? n with
        | some i => some (.const (ib.ctors.getD i n) ls)
        | none => none
    | _ => none
  let binders (e : Expr) : List BinderInfo :=
    let rec go (e : Expr) (acc : List BinderInfo) : List BinderInfo :=
      match e with
      | .forallE _ _ body bi => go body (acc ++ [bi])
      | _ => acc
    go e []
  unless ren ia.type == ib.type do throwError "{a} and {b}: the types differ"
  for (ca, cb) in ia.ctors.zip ib.ctors do
    unless ca.getString! == cb.getString! do throwError "constructor names differ: {ca}, {cb}"
    let ta := ren (← getConstInfo ca).type
    let tb := (← getConstInfo cb).type
    unless binders ta == binders tb do throwError "{ca}, {cb}: binder kinds differ"
    let ok ← liftTermElabM <| isDefEq ta tb
    unless ok do throwError "constructor types differ:\n  {ca}: {ta}\n  {cb}: {tb}"

/-- Pin a definition's copy to the repository's: `rfl`, or (a recursive definition) the original's
equation lemma, pointwise. -/
syntax "pin_def " ident ident : tactic
macro_rules
  | `(tactic| pin_def $c $f) => do
    let e := Lean.mkIdent (f.getId.str "eq_def")
    `(tactic| first
      | rfl
      | ((repeat' (apply funext; intro)); rw [$e:ident]; unfold $c:ident;
          first | rfl | (split <;> rfl) | (split <;> (try split) <;> rfl) |
            (split <;> (try split) <;> (try split) <;> rfl)))

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.dupNamespace false
