import Risch.K0.Wrappers

/-!
# ADR 0057 K0-2b: no wrapper's proof rests on a pinned ℚ proof

Each `Risch.K0.Wrap.X` is meant to show that the pinned ℚ statement is an instance of the generic one,
so its proof must not use a pinned ℚ theorem, except where that theorem is reached through the
definitions in the wrapper's own statement. Over ℚ, `phiInf := Classical.choose (atInf_equiv …)`
and the `Fact` instance at infinity (from `irreducible_atInf`) cannot be avoided.

For every theorem in `Risch.K0.Wrap`, the check computes the pinned ℚ theorems reachable from its
**statement**, and the ones reachable from its **proof**. The second set must be contained in the
first. "Reachable" is transitive through every declaration of a `Risch` module, including private
and auxiliary declarations and the generic chain `Risch.GC.K`. The walk does not descend into
Mathlib or other non-`Risch` modules, which cannot refer back to `Risch`.

This keeps the ADR 0057 amendments review's M-1 fixed. Before the fix, `phiInf_eq` was proved from ℚ's
`phiInf_unique`, and nine wrappers reached it. Negative controls: `scripts/test_k0_wrappers.py`, D1–D4.
-/

open Lean Elab Command

-- Theorems declared in this file (the controls) are elaborated synchronously, so that the check sees
-- their proofs.
set_option Elab.async false

namespace Risch.K0.WrapDeps

/-- The pinned ℚ statements that have wrappers (`Test/K0Wrappers.lean`). -/
def pinned : List Name :=
  [`Risch.GC.mem_span_of_checkMaxAt, `Risch.GC.span_eq_integralClosure, `Risch.GC.irreducible_atInf,
   `Risch.GC.atInf_equiv, `Risch.GC.exists_expansion, `Risch.GC.place_ideal, `Risch.GC.fibre_complete,
   `Risch.GC.fibre_complete_atInf, `Risch.GC.wdiv_exists, `Risch.GC.val_bridge,
   `Risch.GC.val_bridge_inf, `Risch.GC.L_basis, `Risch.GC.L_eq_bot, `Risch.GC.prin_sound,
   `Risch.GC.reduced_of_check, `Risch.GC.reduced_unique, `Risch.GC.reduced_principal,
   `Risch.GC.constField_eq_rat, `Risch.GC.constField_of_checkFibre,
   `Risch.GC.constField_of_checkFibre_inf, `Risch.GC.phiInf_unique, `Risch.G5.checkPrin_complete]

/-- Is `n` declared in a `Risch` module (or in the current file)? -/
def inRisch (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Risch).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => true

/-- The pinned theorems reachable from `roots`, transitively through `Risch` declarations. -/
def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let pin := NameSet.ofList pinned
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if pin.contains n then
      hits := hits.insert n
      continue
    if !inRisch env n then continue
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet.toArray do
      unless seen.contains c do stack := stack.push c
  return hits

/-- The wrappers that must exist (one per pinned statement), so the check is not vacuous. -/
def wrappers : List Name := pinned.map fun n =>
  if n == `Risch.GC.phiInf_unique then `Risch.K0.Wrap.phiInf_unique'
  else `Risch.K0.Wrap ++ n.componentsRev.head!.toString.toName

/-- `#check_wrapper_deps`: every theorem in `Risch.K0.Wrap` reaches pinned ℚ theorems only through
its statement. -/
elab "#check_wrapper_deps" : command => do
  let env ← getEnv
  let thms := env.constants.fold (init := #[]) fun acc n ci =>
    if (`Risch.K0.Wrap).isPrefixOf n && ci.isTheorem then acc.push n else acc
  for w in wrappers do
    unless thms.contains w do throwError "missing wrapper {w}"
  let mut bad := #[]
  for n in thms do
    let some ci := env.find? n | continue
    let ofType := reach env ci.type.getUsedConstants
    let ofProof := reach env (((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
    let some v := ci.value? (allowOpaque := true) | throwError "{n}: no proof term"
    if wrappers.contains n && !(v.getUsedConstants.any fun c => (`Risch.GC.K).isPrefixOf c) then
      throwError "{n}: its proof does not use the generic chain Risch.GC.K"
    let extra := ofProof.toList.filter (!ofType.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do
    throwError "wrappers whose proofs use pinned ℚ theorems beyond their statements:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"wrapper dependency check passed ({thms.size} theorems in Risch.K0.Wrap)"

end Risch.K0.WrapDeps

-- controls (scripts/test_k0_wrappers.py) are inserted here

#check_wrapper_deps
