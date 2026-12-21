import Lean
import Risch.Lint.DroppedHypBaseline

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
A hypothesis about variables the theorem does not use at all is not flagged. Nor is one the theorem
restates (the lead, 2026-12-20): it binds the same name with a definitionally equal type, after the
section variables in that type are replaced by the theorem's binders (`restatedVars`); a same-named binder
with a different type is still flagged.

**Opt-out:** `omit h in` before the theorem (a deliberate generalization, written in the source); or
`include h in` to keep it. The check is an error, under the option `risch.linter.droppedHyp` (default
`true`). **Baseline** (the lead, 2026-12-19): the flags present when the linter landed are listed in
`Risch.Lint.droppedHypBaseline` and not reported; the list can only shrink (`scripts/check_lint_baseline.py`).
**Exempt:** modules under `Risch.GC.K` and `Risch.GC.C5*` (never edited, so their flags cannot be fixed). Imported at the bottom of `Risch/`'s import graph, so every `Risch/` file runs it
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

/-- The `declId` and `declSig` of a `theorem` or Mathlib `lemma` command, if it is one. -/
def theoremDecl? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``Lean.Parser.Command.declaration && stx[1].isOfKind ``Lean.Parser.Command.theorem then
    some (stx[1][1], stx[1][2])
  else if stx.getKind == `lemma then some (stx[1][1], stx[1][2])
  else none

/-- The theorem's own binders, from its signature `declSig` (`none`: an anonymous binder, `[C]` or `_`). -/
def ownBinders (declSig : Syntax) : Array (Option Name) := Id.run do
  let mut out := #[]
  for b in declSig[0].getArgs do
    if b.isOfKind ``Lean.Parser.Term.instBinder then
      let oi := b[1]
      out := out.push (if oi.getNumArgs > 0 && oi[0].isIdent then some oi[0].getId else none)
    else if b.isOfKind ``Lean.Parser.Term.explicitBinder || b.isOfKind ``Lean.Parser.Term.implicitBinder ||
        b.isOfKind ``Lean.Parser.Term.strictImplicitBinder then
      for x in b[1].getArgs do out := out.push (if x.isIdent then some x.getId else none)
    else if b.isIdent then out := out.push (some b.getId)
    else out := out.push none
  return out

/-- Where the theorem's own binders start among `ty`'s leading binders: the last position, at most `g`,
from which the binder names follow `own` (an anonymous entry matches any name). `g` is the number of
section variables matched greedily (`includedVars` with no limit); section variables can only be before
the theorem's own binders, so a greedy match past that position was the theorem's own binder with a
section variable's name (`{inp}` again), and the last fitting position at most `g` undoes exactly those.
(The first fitting position would be wrong: with only anonymous own binders, `[NeZero n]`, it is `0`, and
no section variable would count as included.) `none` if no position fits. Used only when the theorem has
binders of its own. -/
def ownStart (own : Array (Option Name)) (ty : Expr) (g : Nat) : Option Nat := Id.run do
  let mut names : Array Name := #[]
  let mut t := ty
  while true do
    match t with
    | .forallE n _ body _ => names := names.push n; t := body
    | _ => break
  if own.size > names.size then return none
  let top := min g (names.size - own.size)
  for k in [0:top + 1] do
    let i := top - k
    let mut ok := true
    for j in [0:own.size] do
      match own[j]! with
      | some x => if names[i + j]! != x then ok := false
      | none => pure ()
    if ok then return some i
  return none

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
def includedVars (vars : Array Expr) (ty : Expr) (limit : Nat) : MetaM (Array Bool) := do
  let mut inc : Array Bool := #[]
  let mut t := ty
  let mut matched : Array Expr := #[]
  for v in vars do
    if matched.size ≥ limit then inc := inc.push false; continue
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

/-- The dropped section variables the theorem restates (the lead, 2026-12-20): the theorem binds the same
name among its own binders (positions `limit … limit + own.size` of `ty`), with a definitionally equal type
once the section variables are replaced by the theorem's binders: the included ones by the binders they
matched, and dropped ones by the theorem's same-named binders when those are restated themselves (in
section order, so `hf : superF C = some f` maps over the theorem's own `C`, `f`). A same-named binder whose
type differs is not a restatement. -/
def restatedVars (vars : Array Expr) (inc : Array Bool) (ty : Expr) (limit nOwn : Nat) :
    MetaM (Array Bool) :=
  forallBoundedTelescope ty (some (limit + nOwn)) fun xs _ => do
    let mut src : Array Expr := #[]
    let mut dst : Array Expr := #[]
    let mut k := 0
    for v in vars, b in inc do
      if b then
        if h : k < xs.size then src := src.push v; dst := dst.push xs[k]
        k := k + 1
    let mut out : Array Bool := #[]
    for v in vars, b in inc do
      if b then out := out.push false; continue
      let d ← v.fvarId!.getDecl
      let vty := (← instantiateMVars d.type).replaceFVars src dst
      let mut found : Option Expr := none
      for j in [limit:min (limit + nOwn) xs.size] do
        let x := xs[j]!
        let xd ← x.fvarId!.getDecl
        if xd.userName == d.userName && !d.userName.hasMacroScopes then found := some x
      match found with
      | none => out := out.push false
      | some x =>
        -- every section variable in the type must have been replaced
        let foreign := vars.any fun w => vty.containsFVar w.fvarId!
        let ok ← if foreign then pure false else
          try isDefEq vty (← x.fvarId!.getType) catch _ => pure false
        if ok then src := src.push v; dst := dst.push x
        out := out.push ok
    return out

/-- The baseline as a map (built once). -/
def baselineMap : Std.HashMap Name (List Name) := Std.HashMap.ofList droppedHypBaseline

/-- Modules exempt from the linter: `Risch.GC.K.*` and `Risch.GC.C5*.*` (never edited; CLAUDE.md), as
`scripts/check_imports.py` exempts them from importing it. -/
def exemptModule (m : Name) : Bool :=
  match m.components with
  | r :: g :: x :: _ => r == `Risch && g == `GC && (x == `K || x.toString.startsWith "C5")
  | _ => false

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
  if exemptModule (← getMainModule) then return
  let cmd := stx
  let some (declId, declSig) := theoremDecl? cmd | return
  let some c ← declaredConst? declId | return
  let some info := (← getEnv).find? c | return
  let flagged ← runTermElabM fun vars => do
    -- with no binders of its own, any leading binder may be a section variable's
    let own := ownBinders declSig
    let greedy ← includedVars vars info.type vars.size
    let g := (greedy.filter id).size
    let limit := if own.isEmpty then g else (ownStart own info.type g).getD g
    let inc ← if limit == g then pure greedy else includedVars vars info.type limit
    let decls ← vars.mapM (·.fvarId!.getDecl)
    -- dropped variables the theorem restates with the same name and a definitionally equal type
    let restated ← if own.isEmpty then pure (vars.map fun _ => false) else
      restatedVars vars inc info.type limit own.size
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
    let mut out : Array (Name × MessageData) := #[]
    for d in decls, b in inc, ty in types, r in restated do
      if b || r || omitted.contains d.userName || d.binderInfo.isInstImplicit then continue
      unless ← Meta.isProp d.type do continue
      if reachesIncluded d.fvarId then
        -- printed here, in the variables' context (a `MessageData` printed later shows `_fvar.…`)
        let mut with_ : Array MessageData := #[]
        for e in decls, b' in inc do
          if !b' && e.fvarId != d.fvarId && ty.containsFVar e.fvarId then
            if e.userName.hasMacroScopes then
              let s ← ppExpr (← instantiateMVars e.type)
              with_ := with_.push m!"[{s}]"
            else with_ := with_.push m!"{e.userName}"
        if with_.isEmpty then out := out.push (d.userName, m!"{d.userName}")
        else out := out.push (d.userName,
          m!"{d.userName} (with {MessageData.joinSep with_.toList ", "}, also dropped)")
    return out
  -- the baseline's allowance for this theorem
  let allowed := baselineMap.getD c []
  let flagged := (flagged.filter fun (n, _) => !allowed.contains n).map (·.2)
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
