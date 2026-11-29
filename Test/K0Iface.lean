import Risch.K0.Compat
import Risch.K0.Wrappers
import Risch.GC.K.BaseChange

/-!
# ADR 0057 K0-2a: the interface check (Appendix C, v3 rules), on the library

The check of `notes/decisions/0057-k0-generic-stack.md` §4 "The interface check" and Appendix C
(rules signed off 2026-11-24; the K0-2a lists signed off 2026-11-24; K0-2b's changes for the lead's
trust-base sign-off: the K chain's modules in scope, the now-generic Mathlib side off the allowlist,
A.10's ℚ→K bridges on it). Scope: the
declarations under `Risch.GC` declared in the generic stack's modules (`mods`) or named in `extra`
(generic declarations in modules shared with ℚ proofs), minus the exact allowlist of ℚ
declarations (`allow`), which the build keeps beside the generic ones. Rules I1–I4 as in Appendix C.
Negative controls: `scripts/test_k0_iface.py`.
-/

open Lean Elab Command Meta in
/-- I2 at one application node: a generic-structure constant applied to (something reducing to) ℚ. -/
def nodeLeak (generic : List Name) (x : Expr) : MetaM (Option String) := do
  unless x.isApp do return none
  if let .const g _ := x.getAppFn then
    if generic.contains g || generic.contains g.getPrefix then
      let args := x.getAppArgs
      if h : 0 < args.size then
        let k := args[0]
        if !k.hasLooseBVars && !k.hasFVar && !k.hasMVar then
          let k' ← try whnf k catch _ => pure k
          if k'.isConstOf ``Rat then return some s!"{g} applied to {k}"
  return none

open Lean Elab Command Meta in
/-- I2 on `x`: the first leak in preorder (an application before its subterms, the argument before the
function, a binder's body before its type, a `let`'s body, value, type): the order of the unmemoized
walk. Memoized per subexpression (debt 22, lead 2026-11-29): a subexpression's result depends only on
it (the test reads closed terms only), and proof terms share subexpressions heavily. -/
partial def leakMemo (generic : List Name) (x : Expr) :
    StateRefT (Std.HashMap Expr (Option String)) MetaM (Option String) := do
  let key := x
  if let some r := (← get).get? key then return r
  let r ← match ← nodeLeak generic x with
    | some r => pure (some r)
    | none => match x with
      | .app f a => do
        match ← leakMemo generic a with
        | some r => pure (some r)
        | none => leakMemo generic f
      | .lam _ t b _ | .forallE _ t b _ => do
        match ← leakMemo generic b with
        | some r => pure (some r)
        | none => leakMemo generic t
      | .letE _ t v b _ => do
        match ← leakMemo generic b with
        | some r => pure (some r)
        | none => match ← leakMemo generic v with
          | some r => pure (some r)
          | none => leakMemo generic t
      | .mdata _ b | .proj _ _ b => leakMemo generic b
      | _ => pure none
  modify (·.insert key r)
  return r

open Lean Elab Command Meta in
elab "#k0_iface_check " "ns " ns:ident " mods " "[" ms:ident,* "]" " extra " "[" ex:ident,* "]" " allow " "[" al:ident,* "]" :
    command => do
  let env ← getEnv
  let nsN := ns.getId
  let mods : Array Name := ms.getElems.map (·.getId)
  let allow : Array Name := al.getElems.map (nsN ++ ·.getId)
  let extra : Array Name := ex.getElems.map (nsN ++ ·.getId)
  let denyMods : List Name := [`Risch.NumField, `Risch.Fac, `Risch.AlgC.F2, `CompPoly.Fields.Extension]
  let denyExact : List Name := [`Risch.GC.PQ, `Risch.GC.pX, `Risch.GC.pC, `Risch.GC.ofList,
    `Risch.GC.checkIrrQ, `Risch.GC.checkIrrQZ, `Risch.GC.IrrCert]
  let generic : List Name := [`Curve, `OrderBasis, `MaxCert, `LCert, `PCert, `Mat, `SZ, `K.PlaceWK,
    `K.FibreWK, `K.WSuppK, `K.SRepK].map (nsN ++ ·)
  let userName (n : Name) : Name := (privateToUserName? n).getD n
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let isAux (s : String) : Bool := s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
    s.startsWith "eq_" || s == "eq_def"
  -- declarations Lean generates for a structure (constructor, projections, recursors, `noConfusion`,
  -- `sizeOf` and injectivity lemmas): they go with an allowlisted structure
  let isStructGen (a n : Name) : Bool := (getStructureInfo? env a).isSome && a.isPrefixOf n &&
    (env.isProjectionFn n || (match env.find? n with
      | some (.ctorInfo _) | some (.recInfo _) => true | _ => false) ||
      isAuxRecursor env n || isNoConfusion env n ||
      (n.components.drop a.components.length).any fun c =>
        ["mk", "casesOn", "recOn", "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec",
         "ext", "ext_iff", "ctorIdx", "_flat_ctor", "_default", "_sizeOf_1", "_sizeOf_inst"].contains
          c.toString)
  let isAllowed (n : Name) : Bool := allow.any fun a =>
    let u := userName n
    a == u || isStructGen a u ||
      (a.isPrefixOf u && (u.components.drop a.components.length).all fun c => isAux c.toString)
  let inScope (n : Name) : Bool :=
    nsN.isPrefixOf (userName n) && !isAllowed n &&
      (match modOf n with | none => true | some m => mods.contains m || extra.contains (userName n))
  let isDenied (c : Name) : Bool :=
    (match modOf c with | some m => denyMods.any (·.isPrefixOf m) | none => false) ||
      denyExact.contains c || isAllowed c
  let follow (c : Name) : Bool := !inScope c &&
    (match modOf c with | some m => m.getRoot == `Risch | none => true)
  let stripOpt (e : Expr) : Expr :=
    e.replace fun x => if x.isAppOfArity ``optParam 2 then some x.appFn!.appArg! else none
  let exprsOf (c : Name) : List Expr := match env.find? c with
    | some ci => (ci.type :: (match ci.value? with | some v => [v] | none => [])).map stripOpt
    | none => []
  let mut memo : Std.HashMap Name (Option String) := {}
  -- debt 22: I2's results per subexpression, and I1's two verdicts (denied, follow) per constant
  let mut leakCache : Std.HashMap Expr (Option String) := {}
  let mut verdicts : Std.HashMap Name (Bool × Bool) := {}
  let mut bad : Array String := #[]
  let mut seen : Nat := 0
  let cands := (env.constants.map₁.toList ++ env.constants.map₂.toList).filter fun (n, _) => inScope n
  for (n, ci) in cands do
    seen := seen + 1
    let es := exprsOf n
    -- I4
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n then
      bad := bad.push s!"I4 {n} has @[implemented_by] or @[extern]"
    -- I3: definitions (data)
    let isData ← liftTermElabM do
      match ci with
      | .thmInfo _ => pure false
      | _ => return !(← isProp ci.type)
    if isData then
      for e in es do
        if let some r := e.getUsedConstants.find? (fun c => c == ``Rat || (``Rat).isPrefixOf c) then
          bad := bad.push s!"I3 {n} (a definition) uses {r}"
          break
    for e in es do
      -- I2 on the declaration itself
      let (r0, lc) ← liftTermElabM ((leakMemo generic e).run leakCache)
      leakCache := lc
      if let some r := r0 then bad := bad.push s!"I2 {n}: {r} (the K := ℚ default)"
      for c in e.getUsedConstants do
        let ck := c
        let v := match verdicts.get? ck with
          | some v => v
          | none => (isDenied c, follow c)
        verdicts := verdicts.insert ck v
        if v.1 then
          bad := bad.push s!"I1 {n} uses {c}"
        else if v.2 then
          let mut hit : Option String := memo.getD c none
          if !memo.contains c then
            let mut stack : Array Name := #[c]
            let mut visited : Std.HashSet Name := {}
            while !stack.isEmpty && hit.isNone do
              let d := stack.back!
              stack := stack.pop
              if visited.contains d then continue
              visited := visited.insert d
              if let some (some h) := memo.get? d then hit := some h; break
              for ed in exprsOf d do
                if hit.isNone then
                  let (r1, lc) ← liftTermElabM ((leakMemo generic ed).run leakCache)
                  leakCache := lc
                  if let some r := r1 then hit := some s!"{d}: {r}"
                for u in ed.getUsedConstants do
                  if hit.isNone then
                    if isDenied u then hit := some s!"{d} uses {u}"
                    else if follow u && !visited.contains u then stack := stack.push u
            memo := memo.insert c hit
          if let some h := hit then bad := bad.push s!"I1/I2 {n} uses {c}, which reaches {h}"
  if bad.isEmpty then
    logInfo m!"interface check passed: {seen} declarations in scope under {nsN}"
  else
    throwError "interface check failed:\n{String.intercalate "\n" bad.toList}"


#k0_iface_check ns Risch.GC mods [Risch.GC.Defs, Risch.GC.Places.Defs, Risch.GC.Div.Defs,
  Risch.GC.Generic, Risch.GC.K.Band, Risch.GC.K.BaseChange, Risch.GC.K.Bridge, Risch.GC.K.Defs, Risch.GC.K.DivDefs, Risch.GC.K.Elem, Risch.GC.K.Expansion, Risch.GC.K.Fibre, Risch.GC.K.FibreLocal, Risch.GC.K.G3a, Risch.GC.K.G3b, Risch.GC.K.G4a, Risch.GC.K.G4b, Risch.GC.K.G4c, Risch.GC.K.Ideal, Risch.GC.K.InfBand, Risch.GC.K.InfLocal, Risch.GC.K.Infinity, Risch.GC.K.Key, Risch.GC.K.LinAlg, Risch.GC.K.Maximal, Risch.GC.K.OrderGlue, Risch.GC.K.Pad, Risch.GC.K.Place, Risch.GC.K.PrinComplete, Risch.GC.K.Rep, Risch.GC.K.RepExt, Risch.GC.K.Series, Risch.GC.K.Valuation] extra [numPolyL] allow [PQ, pX, pC, ofList, pXK_rat, pCK_rat, ofListK_rat,
  IrrCert, instInhabitedIrrCert, instInhabitedIrrCert.default,
  redQ, checkIrrQ, Curve.spec, checkIrr,
  checkIrrQZ, PlaceW, instInhabitedPlaceW, instInhabitedPlaceW.default, PlaceW.xs, PlaceW.G,
  PlaceW.elemSeries, checkPlace, FibreW, instInhabitedFibreW, instInhabitedFibreW.default, checkFibre,
  PlaceW.xSeries, IsExpansion, OC, IsPlaceValuation,
  factAtInf, instFractionOC, phiInf, InfPlace, Place, Place.val, Divisor, LSpace, PrincipalRel,
  Place.IsRational, IsReducedAlong, PlaceIs, wdivFun, powB, powBK_rat, checkSupp, finBand, memFin,
  bandFin, psiFin, infCoords, infBand, memInf, psiInf, checkL, vElem, LIdx, basisL, ordFin, ordInf,
  checkPrin, checkRed, aElem, WSupp, instInhabitedWSupp, instInhabitedWSupp.default, checkMults,
  WSupp.placeAt, Curve.baseChange, toPoly_baseChange, irreducible_baseChange_superF]
