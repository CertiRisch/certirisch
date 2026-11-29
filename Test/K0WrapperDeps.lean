import Risch.K0.Wrappers
import Risch.G5.Sound
import Risch.G5.Run
import Risch.G5.Kprime5
import Risch.G5.RiemPlace
import Risch.G5.RiemReduced
import Risch.G5.RedPrincipal
import Risch.G5.RedOverPl
import Risch.G5.RedDS2
import Risch.G5.RedInfVal
import Risch.G5.RedBridge
import Risch.G5.RankLeftInv
import Risch.G5.S5Prep
import Risch.G5.RedGood
import Risch.G5.RedBasic
import Risch.G5.S5Disc
import Risch.G5.S5Psi
import Risch.G5.TaylorRowSpec
import Risch.G5.SheetHom
import Risch.G5.RedCoords
import Risch.G5.LemmaS5
import Risch.G5.InfBound
import Risch.G5.SheetZero
import Risch.G5.Unram
import Risch.G5.Points
import Risch.G5.OCEquiv
import Risch.G5.PsiReg
import Risch.G5.XMults
import Risch.G5.DivSheet
import Risch.G5.SheetInt
import Risch.G5.ValPi
import Risch.G5.DiscRoots
import Risch.G5.NilDisc
import Risch.G5.OrderBranch
import Risch.G5.IntBasis
import Risch.G5.GoodPrime
import Risch.G5.Det
import Risch.G5.TaylorPrefix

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

The walk is memoized (debt 22, 2026-11-29): `closeAll` computes, once per command, the pinned theorems
reachable from every constant the checked theorems reach, one strongly connected component at a time
(an inductive type and its constructors form cycles), and each theorem's two sets are read from it
(`reachM`). The sets are the ones the unmemoized walk computed: on main's 444 theorems in scope the two
agreed exactly (spike, `~/scratch/debt22`), and the walk took 1.6 s instead of 49 s.

This keeps the ADR 0057 amendments review's M-1 fixed. Before the fix, `phiInf_eq` was proved from ℚ's
`phiInf_unique`, and nine wrappers reached it. Negative controls: `scripts/test_k0_wrappers.py`, D1–D7.

**The one named exception (lead, 2026-11-26, debt 21 S1): `Risch.GC.atInf_equiv` reached as the
definition of `phiInf`.** ℚ's `phiInf C := Classical.choose (atInf_equiv (C := C))`, so any bridge
between the two `phiInf`s (`Risch.K0.phiInf_eq`) needs `Classical.choose_spec (atInf_equiv …)`: what
`phiInf` *is*, not a use of ℚ's theorem as a lemma. A G5 wrapper's statement need not mention `phiInf`
(the S0 spike's `checkK5_sound`: its proof reaches `atInf_equiv` only through `phiInf_eq`). So an
occurrence of `Risch.GC.atInf_equiv` is not counted when it is exactly the proof argument of
`Classical.choose` or `Classical.choose_spec` **and** the declaration it occurs in is `Risch.GC.phiInf`
itself or has a statement that mentions `Risch.GC.phiInf` (the definition-level dependency only; lead,
2026-11-27: `phiInf`, `phiInf_xF`, `phiInf_yF`, `Risch.K0.phiInf_eq`), or the declaration is the
auxiliary proof `phiInf._proof_k` that the elaborator makes of `Classical.choose`'s argument in
`phiInf`'s body (`phiAux`). Every other occurrence of it
(destructured, or `choose_spec` in a declaration whose statement does not mention `phiInf`), and every
occurrence of any other pinned theorem, is counted as before (controls D5, D6, D7; D8, D9 the exception).

**Structures (debt 21 S2, 2026-11-27).** A structure or inductive type a statement names means its
fields: the walk reads its constructors too. So a proof that builds or takes apart `SuppFacts` or
`LSpec` (whose fields need `BasisFacts C.atInf`, so the `Fact` instance at infinity, so
`irreducible_atInf`) reaches nothing its statement does not (control E5; E4: a structure whose fields
do not involve a pinned theorem excuses nothing).

**The divisor layer (debt 21 S2) and the places layer (S3).** `#check_div_wrappers` applies the same
rule to every theorem of the ℚ divisor and places proof modules (`wrapModules`), which debt 21 S2
and S3 made wrappers of the generic ones, and requires each to use `Risch.GC.K` in its proof or
statement (a wrapper or a conversion lemma), except those in `keptQ`. S3 folded in
`Risch.K0.Wrap`'s copies of the pinned ℚ theorems: each pinned theorem but G5's (`inPlace`) must
now be in that scope, so the check covers it in place. Controls E1–E5, F1
(`scripts/test_k0_wrappers.py`).

**The G5 modules (debt 21 S5–S8).** `g5Modules`, with `Risch.G5.K` accepted as the generic chain,
a per-module guard (each listed module imported, with a theorem in scope) and the theorem-count floor.
Controls G1–G4 (`scripts/test_k0g5_wrappers.py`) compile a copy of this file narrowed to the G5
imports and scope.
-/

open Lean Elab Command

-- Theorems declared in this file (the controls) are elaborated synchronously, so that the check sees
-- their proofs.
set_option Elab.async false

namespace Risch.K0.WrapDeps

/-- The pinned ℚ statements (ADR 0025, ADR 0029, ADR 0038 C4-S1) proved from the generic ones: in place (`inPlace`, debt 21 S2–S3) or through `Risch.K0.Wrap` (G5's, `Test/K0Wrappers.lean`). -/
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

/-- Is `e` the proof argument `atInf_equiv …` of a `Classical.choose`/`Classical.choose_spec`? -/
def isChoiceOfAtInf (f : Expr) (args : Array Expr) : Bool :=
  (f.isConstOf ``Classical.choose || f.isConstOf ``Classical.choose_spec) && args.size ≥ 3 &&
    args[2]!.getAppFn.isConstOf `Risch.GC.atInf_equiv

/-- Does `e` mention `Risch.GC.atInf_equiv` other than as exactly the proof argument of
`Classical.choose`/`Classical.choose_spec` (whose own arguments are still searched)? Subterms are
visited once (proof terms share them heavily). -/
partial def otherAtInf (e : Expr) : StateM (Std.HashSet Expr) Bool := do
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .const n _ => return n == `Risch.GC.atInf_equiv
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if isChoiceOfAtInf f args then
      for x in args[2]!.getAppArgs do
        if ← otherAtInf x then return true
      for k in [0:args.size] do
        if k != 2 then
          if ← otherAtInf args[k]! then return true
      return false
    if ← otherAtInf f then return true
    for x in args do
      if ← otherAtInf x then return true
    return false
  | .lam _ t b _ | .forallE _ t b _ => return (← otherAtInf t) || (← otherAtInf b)
  | .letE _ t v b _ => return (← otherAtInf t) || (← otherAtInf v) || (← otherAtInf b)
  | .mdata _ b | .proj _ _ b => otherAtInf b
  | _ => return false

/-- May the named exception apply inside `ci`? Only in `Risch.GC.phiInf` itself, or in a declaration
whose statement mentions `Risch.GC.phiInf` (lead, 2026-11-27). -/
def phiOK (ci : ConstantInfo) : Bool :=
  ci.name == `Risch.GC.phiInf || ci.type.getUsedConstantsAsSet.contains `Risch.GC.phiInf

/-- Is `ci` an auxiliary proof of `phiInf`'s body (`Risch.GC.phiInf._proof_k`) whose value is exactly
`atInf_equiv …`, and which `phiInf`'s own value uses? The elaborator compiles `phiInf` as
`Classical.choose (phiInf._proof_k C)`, so this is `Classical.choose`'s proof argument moved into its
own declaration: part of `phiInf`'s definition. (A declaration merely *named* `phiInf._proof_k` that
`phiInf` does not use is not: control D10.) -/
def phiAux (env : Environment) (ci : ConstantInfo) : Bool :=
  ci.name.getPrefix == `Risch.GC.phiInf &&
    ((env.find? `Risch.GC.phiInf).bind (·.value? (allowOpaque := true))).any
      (·.getUsedConstantsAsSet.contains ci.name) &&
    (match ci.name with | .str _ s => s.startsWith "_proof_" | _ => false) &&
    match ci.value? (allowOpaque := true) with
    | some v => (lamBody v).getAppFn.isConstOf `Risch.GC.atInf_equiv
    | none => false
where
  /-- The body under the value's leading `fun`s (the declaration's own parameters). -/
  lamBody : Expr → Expr
    | .lam _ _ b _ => lamBody b
    | e => e

/-- The constants of the binder types of `e`'s leading `fun`s, and of the arguments of its body's head
(for `phiAux`: everything but the head `atInf_equiv`). -/
def auxConsts : Expr → NameSet
  | .lam _ t b _ => (auxConsts b).toList.foldl (fun a n => a.insert n) t.getUsedConstantsAsSet
  | e => e.getAppArgs.foldl (fun a x => x.getUsedConstantsAsSet.toList.foldl (fun a n => a.insert n) a) {}

/-- The constants of `e`, without `Risch.GC.atInf_equiv` when `ok` (from `phiOK`) and its every
occurrence is the named exception. -/
def usedConsts (ok : Bool) (e : Expr) : NameSet :=
  let s := e.getUsedConstantsAsSet
  if ok && s.contains `Risch.GC.atInf_equiv && !((otherAtInf e).run' {}) then
    s.erase `Risch.GC.atInf_equiv
  else s

/-- The constants of a declaration's statement and proof or body, under `usedConsts`. -/
def declConsts (env : Environment) (ci : ConstantInfo) : NameSet :=
  let t := usedConsts (phiOK ci) ci.type
  match ci.value? (allowOpaque := true) with
  | some v =>
    let vs := if phiAux env ci then auxConsts v else usedConsts (phiOK ci) v
    vs.toList.foldl (fun a n => a.insert n) t
  | none => t

/-- A declaration's successors in the walk: none for a pinned theorem (a hit, not expanded) or a
non-`Risch` constant; else the constants of its statement and proof or body (`declConsts`), and for a
structure or inductive type its constructors (debt 21 S2). -/
def succsOf (env : Environment) (pin : NameSet) (n : Name) : Array Name :=
  if pin.contains n || !inRisch env n then #[] else
  match env.find? n with
  | none => #[]
  | some ci =>
    Id.run do
      let mut s := (declConsts env ci).toList.toArray
      -- a structure or inductive type means its fields: walk its constructors' types too (debt 21 S2)
      if let .inductInfo ii := ci then
        for c in ii.ctors do
          s := s.push c
      return s

/-- The memo of the walk (debt 22): for each constant visited, the pinned theorems reachable from it
(itself included when pinned). -/
abbrev Memo := Std.HashMap Name NameSet

/-- One Tarjan frame: the node, its successors, the next successor to visit. -/
structure Frame where
  n : Name
  succs : Array Name
  i : Nat

/-- Extend `memo` to every constant reachable from `roots`, one strongly connected component at a time
(Tarjan, iteratively: the walk's graph has cycles, an inductive type and its constructors). A
component's members get the same set: the pinned members, and the sets of the components its edges
leave to (already complete). Each constant's successors are computed once per run. -/
def closeAll (env : Environment) (roots : Array Name) (memo0 : Memo := {}) : Memo := Id.run do
  let pin := NameSet.ofList pinned
  let mut memo := memo0
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut sstack : Array Name := #[]
  let mut succMap : Std.HashMap Name (Array Name) := {}
  let mut counter := 0
  for r in roots do
    if memo.contains r || index.contains r then continue
    let sr := succsOf env pin r
    succMap := succMap.insert r sr
    index := index.insert r counter; low := low.insert r counter; counter := counter + 1
    sstack := sstack.push r; onStack := onStack.insert r
    let mut work : Array Frame := #[⟨r, sr, 0⟩]
    while h : work.size > 0 do
      let f := work[work.size - 1]
      if h2 : f.i < f.succs.size then
        let w := f.succs[f.i]
        work := work.set! (work.size - 1) { f with i := f.i + 1 }
        if memo.contains w then continue
        if !index.contains w then
          let sw := succsOf env pin w
          succMap := succMap.insert w sw
          index := index.insert w counter; low := low.insert w counter; counter := counter + 1
          sstack := sstack.push w; onStack := onStack.insert w
          work := work.push ⟨w, sw, 0⟩
        else if onStack.contains w then
          low := low.insert f.n (min (low.getD f.n 0) (index.getD w 0))
      else
        work := work.pop
        let v := f.n
        let lv := low.getD v 0
        if h3 : work.size > 0 then
          let p := work[work.size - 1].n
          low := low.insert p (min (low.getD p 0) lv)
        if lv == index.getD v 0 then
          -- pop v's component
          let mut comp : Array Name := #[]
          let mut go := true
          while go do
            match sstack.back? with
            | none => go := false
            | some m =>
              sstack := sstack.pop
              onStack := onStack.erase m
              comp := comp.push m
              if m == v then go := false
          let mut s : NameSet := {}
          for m in comp do
            if pin.contains m then s := s.insert m
            for w in succMap.getD m #[] do
              if let some t := memo.get? w then
                s := t.toList.foldl (fun a x => a.insert x) s
          for m in comp do
            memo := memo.insert m s
  return memo

/-- The pinned theorems reachable from `roots`, read from a memo that `closeAll` built over them. -/
def reachM (memo : Memo) (roots : Array Name) : NameSet :=
  roots.foldl (fun a r => (memo.getD r {}).toList.foldl (fun a x => a.insert x) a) {}

/-- The wrappers that must exist in `Risch.K0.Wrap`, so the check is not vacuous. Debt 21 S3: only
G5's; the other pinned theorems are proved from the generic ones in place, and `#check_div_wrappers`
requires each of them to be in its scope (`inPlace`). -/
def wrappers : List Name := [`Risch.K0.Wrap.checkPrin_complete]

/-- The pinned ℚ theorems proved from the generic ones in place (debt 21 S2, S3): all but G5's. -/
def inPlace : List Name := pinned.filter (· != `Risch.G5.checkPrin_complete)

/-- `#check_wrapper_deps`: every theorem in `Risch.K0.Wrap` reaches pinned ℚ theorems only through
its statement. -/
elab "#check_wrapper_deps" : command => do
  let env ← getEnv
  let thms := env.constants.fold (init := #[]) fun acc n ci =>
    if (`Risch.K0.Wrap).isPrefixOf n && ci.isTheorem then acc.push n else acc
  for w in wrappers do
    unless thms.contains w do throwError "missing wrapper {w}"
  let rootsOf (ci : ConstantInfo) : Array Name × Array Name :=
    ((usedConsts (phiOK ci) ci.type).toList.toArray,
     (((ci.value? (allowOpaque := true)).map (usedConsts (phiOK ci))).getD {}).toList.toArray)
  -- debt 22: one memo for every theorem's walk
  let memo := closeAll env (thms.foldl (fun acc n => match env.find? n with
    | some ci => let (a, b) := rootsOf ci; acc ++ a ++ b
    | none => acc) #[])
  let mut bad := #[]
  for n in thms do
    let some ci := env.find? n | continue
    let (ra, rb) := rootsOf ci
    let ofType := reachM memo ra
    let ofProof := reachM memo rb
    let some v := ci.value? (allowOpaque := true) | throwError "{n}: no proof term"
    if wrappers.contains n && !(v.getUsedConstants.any fun c => (`Risch.GC.K).isPrefixOf c) then
      throwError "{n}: its proof does not use the generic chain Risch.GC.K"
    let extra := ofProof.toList.filter (!ofType.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do
    throwError "wrappers whose proofs use pinned ℚ theorems beyond their statements:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"wrapper dependency check passed ({thms.size} theorems in Risch.K0.Wrap)"

/-! ## Debt 21 S2: the ℚ divisor layer's wrappers -/

/-- The ℚ divisor proof modules whose theorems debt 21 S2 made wrappers of the generic ones. -/
def divModules : List Name :=
  [`Risch.GC.Div.Key, `Risch.GC.Div.Bridge, `Risch.GC.Div.Band, `Risch.GC.Div.G3a,
   `Risch.GC.Div.FibreLocal, `Risch.GC.Div.InfLocal, `Risch.GC.Div.InfBand, `Risch.GC.Div.G3b,
   `Risch.GC.Div.G4a, `Risch.GC.Div.G4b, `Risch.GC.Div.G4c]

/-- The ℚ places proof modules whose theorems debt 21 S3 made wrappers of the generic ones. -/
def placesModules : List Name :=
  [`Risch.GC.OrderGlue, `Risch.GC.Infinity, `Risch.GC.Maximal, `Risch.GC.Places.Series,
   `Risch.GC.Places.Elem, `Risch.GC.Places.Expansion, `Risch.GC.Places.Valuation,
   `Risch.GC.Places.Place, `Risch.GC.Places.Ideal, `Risch.GC.Places.Fibre]

/-- The ℚ G5 proof modules in which debt 21 S5–S8 (batches 1–4) made theorems wrappers of `Risch.G5.K`. -/
def g5Modules : List Name :=
  [`Risch.G5.Sound, `Risch.G5.Run, `Risch.G5.Kprime5, `Risch.G5.RiemPlace, `Risch.G5.RiemReduced,
   `Risch.G5.RedPrincipal, `Risch.G5.RedOverPl, `Risch.G5.RedDS2, `Risch.G5.RedInfVal, `Risch.G5.RedBridge,
   -- debt 21 S6 (batch 2)
   `Risch.G5.RankLeftInv, `Risch.G5.S5Prep, `Risch.G5.RedGood, `Risch.G5.RedBasic, `Risch.G5.S5Disc,
   `Risch.G5.S5Psi, `Risch.G5.TaylorRowSpec, `Risch.G5.SheetHom, `Risch.G5.RedCoords, `Risch.G5.LemmaS5,
   -- debt 21 S7 (batch 3)
   `Risch.G5.InfBound, `Risch.G5.SheetZero, `Risch.G5.Unram, `Risch.G5.Points, `Risch.G5.OCEquiv,
   `Risch.G5.PsiReg, `Risch.G5.XMults,
   -- debt 21 S8 (batch 4)
   `Risch.G5.DivSheet, `Risch.G5.SheetInt, `Risch.G5.ValPi, `Risch.G5.DiscRoots, `Risch.G5.NilDisc,
   `Risch.G5.OrderBranch, `Risch.G5.IntBasis, `Risch.G5.GoodPrime, `Risch.G5.Det, `Risch.G5.TaylorPrefix]
-- (Batch 1 also emptied `S1Deg`, `S0Small`, `S1Prep`, `BaseDisc`, `SheetZeroDiv`, and batch 2 `PowSer`,
-- `ResStep`, `S5Coords`, `Gauss`, `PolySmall`, and batch 3 `ShiftSmall`, `SheetZero2`, `DiscUnique`,
-- `DiscPlace`, `PsiVal`, `OtherSheets`, `Sister`, `BasePt`, and batch 4 `DiscFactor`, `Branch`: every
-- theorem in them was deleted, none wrapped, so they have nothing for this check.)

/-- The modules `#check_div_wrappers` checks. -/
def wrapModules : List Name := divModules ++ placesModules ++ g5Modules

/-- The theorems there that keep a ℚ proof: each is a statement about ℚ's executable checkers only
(`psiInf`, `checkL`, `checkPrin`), proved by unfolding them, whose generic version is about the
generic checkers; a wrapper would need a conversion lemma of the same size. -/
def keptQ : List Name := [`Risch.GC.psiInf_eq, `Risch.GC.checkL_spec, `Risch.GC.checkPrin_eq,
  -- debt 21 S3: ℚ's executable fibre checker, unpacked
  `Risch.GC.checkFibre_spec,
  -- debt 21 S3: `Prop` instances, untouched as instances are (one-line Mathlib proofs)
  `Risch.GC.instFiniteDimensionalFF, `Risch.GC.instTorsionFreeFF, `Risch.GC.instDedekindOC,
  `Risch.GC.instFiniteOC, `Risch.GC.instFreeOC, `Risch.GC.instTorsionFreeOC,
  `Risch.GC.placeIdeal_isPrime,
  -- debt 21 S5: G5 theorems with no `Risch.G5.K` version (used outside the layer)
  `Risch.G5.evK_add, `Risch.G5.evK_polyB, `Risch.G5.toKK_polyB, `Risch.G5.evK_sub, `Risch.G5.evK_yB,
  `Risch.G5.inR_sub, `Risch.G5.inR_y, `Risch.G5.redDiv_single, `Risch.G5.ptsRed_apply,
  `Risch.G5.redDiv_apply, `Risch.G5.redPoly_zero, `Risch.G5.red_principal,
  -- debt 21 S5: generic versions stated over `σ.fieldRange` (`adjoin σp.fieldRange`, `RatK σp.fieldRange`,
  -- `IsIntegral σp.fieldRange`, `σ.fieldRange[X]`), not `ℚ`
  `Risch.G5.overPl_conj_iff, `Risch.G5.liftDiv_ratK, `Risch.G5.liftDiv_alg, `Risch.G5.exists_mem_LSpace,
  -- debt 21 S5: statements about `ℚ`'s own definitions, proved by unfolding them (`choose_spec`, `Iff.rfl`)
  `Risch.G5.coOC_spec, `Risch.G5.mem_evIdeal, `Risch.G5.overPl_inl_iff,
  -- debt 21 S5: kept for a source-text hit (`Risch.AlgC.M1`'s own `placeVal_mul`/`placeVal_inv`)
  `Risch.G5.placeVal_mul, `Risch.G5.placeVal_inv,
  -- debt 21 S6: G5 theorems with no `Risch.G5.K` version (used outside the batch, or by kept ones)
  `Risch.G5.degK_single, `Risch.G5.evK_prod, `Risch.G5.exists_simple_root_K,
  `Risch.G5.exists_simple_root_red, `Risch.G5.goodRed5_unpack, `Risch.G5.lemmaS5, `Risch.G5.map_zLift,
  `Risch.G5.natCast_ne_zero_K, `Risch.G5.natCast_ne_zero_res, `Risch.G5.natDegree_redPoly_ge,
  `Risch.G5.not_dvd_of_mod, `Risch.G5.overPl_card_inf, `Risch.G5.qInt_add, `Risch.G5.qInt_derivative,
  `Risch.G5.qInt_mul, `Risch.G5.qInt_of_map, `Risch.G5.redDiv_add, `Risch.G5.redPoly_X,
  `Risch.G5.redPoly_add, `Risch.G5.redPoly_derivative, `Risch.G5.redPoly_map_int,
  `Risch.G5.redPoly_mul, `Risch.G5.redPoly_ne_zero_of_pUnit, `Risch.G5.redPoly_one,
  `Risch.G5.redPt_big, `Risch.G5.redPt_int, `Risch.G5.shHom_apply, `Risch.G5.toKK_ne_zero_of_pUnit,
  `Risch.G5.two_le_of_mod, `Risch.G5.zLift_unique,
  -- debt 21 S7: no `Risch.G5.K` version
  `Risch.G5.evPt_algebraMap, `Risch.G5.evPt_yOC, `Risch.G5.wdivFun_xMults,
  -- debt 21 S7: `rfl` on ℚ's own definition
  `Risch.G5.vInf_apply,
  -- debt 21 S7: the generic version sums over `LPlaceK (toK s)`, another index type; a wrapper needs an
  -- index equivalence about the size of the ℚ proof (as for S2's executable checkers)
  `Risch.G5.degE_eq_sum,
  -- debt 21 S8: no `Risch.G5.K` version
  `Risch.G5.detQ_eq_det, `Risch.G5.div_on_sheet0, `Risch.G5.exists_good_prime5_inv, `Risch.G5.le_ratBound,
  `Risch.G5.pInt_of_lt, `Risch.G5.pUnit_of_lt, `Risch.G5.pZero_zero, `Risch.G5.isIntegral_yF,
  `Risch.G5.toPoly_monic, `Risch.G5.norm_aeval_le_one, `Risch.G5.norm_algebraMap_rat]

/-- Generated declarations (equation, congruence and injectivity lemmas, structure projections). -/
def autoDecl (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || (env.getProjectionFnInfo? n).isSome ||
    match n with
    | .str _ s => s == "congr_simp" || s == "eq_def" || s == "injEq" || s == "inj" || s == "sizeOf_spec" ||
        (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
    | _ => false

/-- `#check_div_wrappers`: every theorem of `wrapModules` (the divisor modules, debt 21 S2, and the
places modules, S3; the G5 modules with wrappers of `Risch.G5.K`, S5; and every theorem in `Risch.K0.DivCtl` in the current file: the controls)
reaches pinned ℚ theorems only through its statement, as `#check_wrapper_deps` requires of
`Risch.K0.Wrap`; and its proof or statement uses `Risch.GC.K` (it is a wrapper, or a conversion
lemma; for G5, `Risch.G5.K`), except `keptQ`. Every pinned theorem of `inPlace` must be in scope (S3: their
`Risch.K0.Wrap` copies are folded in). -/
elab "#check_div_wrappers" : command => do
  let env ← getEnv
  let inScope (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => wrapModules.contains env.header.moduleNames[i.toNat]!
    | none => (`Risch.K0.DivCtl).isPrefixOf n
  let thms := env.constants.fold (init := #[]) fun acc n ci =>
    if ci.isTheorem && inScope n && !autoDecl env n then acc.push n else acc
  -- debt 21 S5: every listed module is imported and has a theorem in scope (S5's first draft listed the
  -- G5 modules without importing them, and the theorem count did not notice)
  for m in wrapModules do
    unless env.header.moduleNames.contains m do throwError "wrapper module {m} is not imported"
    unless thms.any (fun n => match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]! == m | none => false) do
      throwError "wrapper module {m} has no theorem in scope"
  -- debt 21 S5: 316 theorems with the G5 batch-1 modules (70 of them G5's); without them, 246.
  -- S6: 364 with batch 2 (48 more). S7: 388 with batch 3 (24 more). S8: 426 with batch 4 (38 more)
  if thms.size < 410 then throwError "only {thms.size} theorems in the wrapper modules: the scope is wrong"
  for n in inPlace do
    unless thms.contains n do throwError "pinned theorem {n} is not in the wrapper modules"
  -- debt 22: one memo for every theorem's walk
  let memo := closeAll env (thms.foldl (fun acc n => match env.find? n with
    | some ci => acc ++ (usedConsts (phiOK ci) ci.type).toList.toArray ++
        (((ci.value? (allowOpaque := true)).map (usedConsts (phiOK ci))).getD {}).toList.toArray
    | none => acc) #[])
  let mut bad := #[]
  let mut notWrap := #[]
  for n in thms do
    let some ci := env.find? n | continue
    let some v := ci.value? (allowOpaque := true) | throwError "{n}: no proof term"
    let usesK := (v.getUsedConstants ++ ci.type.getUsedConstants).any fun c =>
      (`Risch.GC.K).isPrefixOf c || (`Risch.G5.K).isPrefixOf c
    if !usesK && !keptQ.contains n then notWrap := notWrap.push n
    let ofType := reachM memo (usedConsts (phiOK ci) ci.type).toList.toArray
    let ofProof := reachM memo ((usedConsts (phiOK ci) v).toList.toArray)
    let extra := ofProof.toList.filter (!ofType.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{n}: {extra}"
  unless notWrap.isEmpty do
    throwError "divisor theorems whose proofs do not use the generic chain Risch.GC.K:\n{MessageData.joinSep (notWrap.toList.map toMessageData) "\n"}"
  unless bad.isEmpty do
    throwError "divisor theorems whose proofs use pinned ℚ theorems beyond their statements:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"divisor wrapper check passed ({thms.size} theorems in {wrapModules.length} modules, {keptQ.length} kept over ℚ, {inPlace.length} pinned in place)"

end Risch.K0.WrapDeps

-- controls (scripts/test_k0_wrappers.py) are inserted here

#check_wrapper_deps

#check_div_wrappers
