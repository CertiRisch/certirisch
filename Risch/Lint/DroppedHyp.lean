import Lean

/-!
# `Risch.Lint.DroppedHyp`: section hypotheses silently dropped from a theorem

Lean includes a section `variable` in a theorem only if the statement mentions it (or `include` names it).
A hypothesis the statement does not mention is silently left out, so the theorem says more than its
text suggests: while the statement is unproved (a draft being signed off) it can be false. That happened
with ADR 0065 C6c-4b's `checkPlaceK_red`: its text mentions neither `σ` nor `hR : R.Realizes σ`, both were
dropped, and the statement held for every `R`, which is false (fixed by `include hR in`, `006a10e95`).
Lean's `linter.unusedSectionVars` covers the opposite direction (included but unused) and does not see it.

**The rule** (the lead, 2026-12-19). After each `theorem`/`lemma`, a section variable `h` is flagged when
- `h` is not included in the theorem, its type is a `Prop` and it is not an instance binder; and
- its type mentions, directly or through other dropped section variables, at least one section variable
  the theorem includes.

(`checkPlaceK_red`: `hR : R.Realizes σ` with `σ` also dropped and `σ`'s type mentioning `R`, included.)
A hypothesis about variables the theorem does not use at all is not flagged.

**Opt-out:** `omit h in` before the theorem (a deliberate generalization, written in the source); or
`include h in` to keep it. The check is an error, under the option `risch.linter.droppedHyp` (default
`true`). Imported at the bottom of `Risch/`'s import graph, so every `Risch/` file runs it
(`scripts/check_imports.py` checks that each file reaches this module).

Which variables were included is read from the theorem's leading binders: Lean abstracts the included
section variables first, in section order, from the same elaboration of the `variable`s that
`runTermElabM` performs here, so each included one appears as a binder with its name and its type.
-/

namespace Risch.Lint

open Lean Elab Command Meta

register_option risch.linter.droppedHyp : Bool := {
  defValue := true
  descr := "flag a Prop section variable dropped from a theorem whose type mentions (directly or \
    through other dropped section variables) a section variable the theorem includes"
}

/-- Every identifier's name in a piece of syntax. -/
partial def identNames (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ n _ => #[n]
  | .node _ _ args => args.foldl (fun acc a => acc ++ identNames a) #[]
  | _ => #[]

/-- The `declId` of a `theorem` or Mathlib `lemma` command, if it is one. -/
def theoremDeclId? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.declaration && stx[1].isOfKind ``Lean.Parser.Command.theorem then
    some stx[1][1]
  else if stx.getKind == `lemma then some stx[1][1]
  else none

/-- The constant a `declId` declared, if it can be found. -/
def declaredConst? (declId : Syntax) : CommandElabM (Option Name) := do
  let id := declId[0].getId.eraseMacroScopes
  let env ← getEnv
  let ns ← getCurrNamespace
  let cands := [ns ++ id, id, (`_root_ ++ id).replacePrefix `_root_ .anonymous]
  for c in cands do
    if env.contains c then return some c
    let p := mkPrivateName env c
    if env.contains p then return some p
  return none

/-- `e` with every universe level replaced by `0`: section variables such as `(K : Type*)` get fresh
universe names in each elaboration, so a binder is matched to its variable up to levels. -/
def eraseLevels (e : Expr) : Expr :=
  e.replace fun
    | .sort _ => some (.sort .zero)
    | .const n _ => some (.const n [])
    | _ => none

/-- For each section variable, whether `ty`'s leading binders include it: an included variable is the
next binder, with its user name (any hygienic name for an anonymous one) and, up to universe levels,
its type. -/
def includedVars (vars : Array Expr) (ty : Expr) : MetaM (Array Bool) := do
  let mut inc : Array Bool := #[]
  let mut t := ty
  let mut matched : Array Expr := #[]
  for v in vars do
    let d ← v.fvarId!.getDecl
    let dty ← instantiateMVars d.type
    match t with
    | .forallE n bty body _ =>
      -- an anonymous binder (`[Fact p]`) has a hygienic name that differs between elaborations: matched by
      -- its binder kind and type
      let nameOk := n == d.userName || (n.hasMacroScopes && d.userName.hasMacroScopes)
      if nameOk && eraseLevels (bty.instantiateRev matched) == eraseLevels dty then
        inc := inc.push true; matched := matched.push v; t := body
      else inc := inc.push false
    | _ => inc := inc.push false
  return inc

/-- Check one command (looking through `… in` wrappers). -/
partial def checkCmd (stx : Syntax) (omitted : Array Name) : CommandElabM Unit := do
  -- `… in` wrappers: `set_option … in` applies its options (as core's `Linter.withSetOptionIn`), `omit … in`
  -- records the omitted names, any other (`open … in`, `include … in`) is looked through
  if stx.isOfKind ``Lean.Parser.Command.in then
    let c1 := stx[0]
    if c1.isOfKind ``Lean.Parser.Command.set_option then
      let opts ← withEnableInfoTree false try (·.1) <$> elabSetOption c1[1] c1[3] catch _ => getOptions
      withScope ({ · with opts }) do checkCmd stx[2] omitted
    else if c1.isOfKind ``Lean.Parser.Command.omit then checkCmd stx[2] (omitted ++ identNames c1[1])
    else checkCmd stx[2] omitted
    return
  unless risch.linter.droppedHyp.get (← getOptions) do return
  let cmd := stx
  let some declId := theoremDeclId? cmd | return
  let some c ← declaredConst? declId | return
  let some info := (← getEnv).find? c | return
  let flagged ← runTermElabM fun vars => do
    let inc ← includedVars vars info.type
    let decls ← vars.mapM (·.fvarId!.getDecl)
    -- dropped variables reachable from each dropped one through types (fvar ids)
    let droppedIds := (vars.zip inc).filterMap fun (v, b) => if b then none else some v.fvarId!
    let incIds := (vars.zip inc).filterMap fun (v, b) => if b then some v.fvarId! else none
    let types ← decls.mapM fun d => instantiateMVars d.type
    let typeOf (id : FVarId) : Option Expr := ((decls.zip types).find? (·.1.fvarId == id)).map (·.2)
    let reachesIncluded (start : FVarId) : Bool := Id.run do
      let mut seen : Array FVarId := #[start]
      let mut todo : Array FVarId := #[start]
      let mut fuel := vars.size * vars.size + 1
      while h : todo.size > 0 do
        if fuel = 0 then break
        fuel := fuel - 1
        let x := todo.back
        todo := todo.pop
        let some ty := typeOf x | continue
        if incIds.any ty.containsFVar then return true
        for y in droppedIds do
          if ty.containsFVar y && !seen.contains y then
            seen := seen.push y; todo := todo.push y
      return false
    -- each flagged hypothesis, with the dropped variables its type mentions, if any (`hR (with σ)`)
    let mut out : Array MessageData := #[]
    for d in decls, b in inc, ty in types do
      if b || omitted.contains d.userName || d.binderInfo.isInstImplicit then continue
      unless ← Meta.isProp d.type do continue
      if reachesIncluded d.fvarId then
        let with_ := (decls.zip inc).filterMap fun (e, b') =>
          if !b' && e.fvarId != d.fvarId && ty.containsFVar e.fvarId then some m!"{e.userName}" else none
        if with_.isEmpty then out := out.push m!"{d.userName}"
        else out := out.push m!"{d.userName} (with {MessageData.joinSep with_.toList ", "}, also dropped)"
    return out
  unless flagged.isEmpty do
    logErrorAt declId m!"section hypothesis(es) dropped from theorem `{c}`: \
      {MessageData.joinSep flagged.toList ", "}. Each one's type mentions a variable the theorem \
      includes (directly or through other dropped variables), but the statement does not mention \
      it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, \
      or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option \
      risch.linter.droppedHyp false to disable)."

/-- The linter: `checkCmd` on each command (also after an error: a proof that fails because it needs a
dropped hypothesis gets this message as its explanation). -/
def droppedHypLinter : Linter where
  run stx := checkCmd stx #[]

initialize addLinter droppedHypLinter

end Risch.Lint
