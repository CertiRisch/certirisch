import Risch.AlgC.M3.RunK1
import Risch.FF.Field
import Risch.Build.Builder

/-!
# ADR 0065 C7a speed-ups: the compiled callers call the fast versions (§29.19; the lead, 2026-12-22)

A `@[csimp]` replaces a definition's calls only in code compiled after the theorem: moving a signed body to another
module, a caller ahead of the theorem, or dropping an import silently brings the slow code back (answers unchanged).
This file reads the compiled IR (`Lean.IR.declMapExt`, stored in the `.olean`s) of each caller (with its `_redArg`, its
lifted lambdas and its specializations, following the compiler's helpers it uses, which may be named after another
declaration) and checks which functions it calls:
- `rbAt` calls `rbFactorS` and not `rbFactor`; `rbAtL` calls `rbFactorLS` and not `rbFactorL` (§29.19 (b), c3);
- `rbFactorS` calls `prinOfKP` and `memoMapM`, `rbFactorLS` `prinOfK3P` and `memoMapM`;
- the signed bodies' compiled code calls the fast versions: `rbFactor` `prinOfKF` (not `prinOfK`), `rbFactor3` and
  `rbFactorL` `prinOfK3F` (not `prinOfK3`), `rbBranch2`, `ratTail2`, `ratTail3` and `rbBranchL` `remBlocksF` (not
  `remBlocks`) (§29.12, §29.18).
- fastpow F1: `Frac.instField`'s `npow`/`zpow` call `Frac.powH`/`Frac.zpowH`, not `npowRec`/`zpowRec`; `FQ.instField`'s
  call `FQpair.npowSq`, not `FQpair.npow`.
- fastpow F3: `visitOrder` calls `powRatioD`, not `powRatio`.
- fastpow F4: `hlist` calls `hinnerF`, not `hinner`.
- fastpow F2: `zpowH` and `instPowH` call `powHM`, not `powH`.
Control: a copy in this file whose fast version and `@[csimp]` come after its caller: the same check finds the slow
call there, so the check can fail.
-/

open Lean IR

namespace Risch.Test.C7aCsimpCalls

/-- The functions an IR body calls (full and partial applications). -/
partial def bodyCallees : FnBody → List Name
  | .vdecl _ _ e b =>
    (match e with
     | .fap c _ => [c]
     | .pap c _ => [c]
     | _ => []) ++ bodyCallees b
  | .jdecl _ _ v b => bodyCallees v ++ bodyCallees b
  | .case _ _ _ alts => alts.toList.flatMap fun a => bodyCallees a.body
  | b => if b.isTerminal then [] else bodyCallees b.body

/-- A called name without its compiler suffixes (`f._redArg`, `f._boxed` → `f`). -/
def baseName (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "_" then baseName p else n
  | _ => n

/-- The IR declarations of `mod` that belong to `caller`: itself, its suffixed forms, specializations at it. -/
def declsOf (env : Environment) (mod caller : Name) : List Decl :=
  match env.getModuleIdx? mod with
  | none => []
  | some idx =>
    let c := toString caller
    (declMapExt.getModuleEntries env idx).toList.filter fun d =>
      let s := toString d.name
      s == c || s.startsWith (c ++ "._") || (s.splitOn ("._at_." ++ c ++ ".")).length > 1

/-- A compiler-made helper (a lifted lambda, a closed term, a specialization), whose code belongs to whatever uses
it: the compiler shares identical helpers between declarations (`rbFactorL` reuses `rbFactor3`'s lambdas). -/
def isHelper (n : Name) : Bool :=
  let s := toString n
  (s.splitOn "._lam_").length > 1 || (s.splitOn "._closed_").length > 1 || (s.splitOn "._at_.").length > 1

/-- The functions `caller`'s compiled code calls (base names), read from module `mod`'s IR, following the helpers it
uses (transitively; each helper read once). -/
partial def callsIn (env : Environment) (mod caller : Name) : List Name := Id.run do
  let mut todo : List FnBody := (declsOf env mod caller).filterMap fun
    | .fdecl (body := b) .. => some b
    | _ => none
  let mut seen : List Name := []
  let mut out : List Name := []
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | b :: rest =>
      todo := rest
      for c in bodyCallees b do
        out := baseName c :: out
        if isHelper c && !seen.contains c then
          seen := c :: seen
          match IR.findEnvDecl env c with
          | some (.fdecl (body := b') ..) => todo := b' :: todo
          | _ => pure ()
  return out

/-- `caller` (in `mod`) has compiled code, calls every name of `yes` and none of `no`. -/
def callsOk (mod caller : Name) (yes no : List Name) : CoreM Bool := do
  let cs := callsIn (← getEnv) mod caller
  return !cs.isEmpty && yes.all cs.contains && !no.any cs.contains

/-- The functions `caller`'s compiled code calls, by their full IR names (helpers followed as in `callsIn`). -/
partial def callsInRaw (env : Environment) (mod caller : Name) : List Name := Id.run do
  let mut todo : List FnBody := (declsOf env mod caller).filterMap fun
    | .fdecl (body := b) .. => some b
    | _ => none
  let mut seen : List Name := []
  let mut out : List Name := []
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | b :: rest =>
      todo := rest
      for c in bodyCallees b do
        out := c :: out
        if isHelper c && !seen.contains c then
          seen := c :: seen
          match IR.findEnvDecl env c with
          | some (.fdecl (body := b') ..) => todo := b' :: todo
          | _ => pure ()
  return out

/-- As `callsOk`, but `no` counts only calls of the function itself (`f`, `f._redArg`, `f._boxed`), not helpers the
compiler shares under its name (`hlist` uses `hinner._redArg._lam_3`, `polyDM`'s coefficient map, shared). -/
def callsOkExact (mod caller : Name) (yes no : List Name) : CoreM Bool := do
  let raw := callsInRaw (← getEnv) mod caller
  let cs := raw.map baseName
  let selfOf (f : Name) : List Name := [f, f ++ `_redArg, f ++ `_boxed, f ++ `_redArg ++ `_boxed]
  return !cs.isEmpty && yes.all cs.contains && !no.any fun f => (selfOf f).any raw.contains

def run2 : Name := `Risch.AlgC.M2.RB.Run2
def runK1 : Name := `Risch.AlgC.M3.RunK1

-- (b), c3: the factor bodies' callers call the fast factor bodies
#guard_msgs in #eval do
  unless ← callsOk run2 `Risch.AlgC.M2.rbAt [`Risch.AlgC.M2.rbFactorS] [`Risch.AlgC.M2.rbFactor] do
    throwError "rbAt"
  unless ← callsOk runK1 `Risch.AlgC.M3.rbAtL [`Risch.AlgC.M3.rbFactorLS] [`Risch.AlgC.M3.rbFactorL] do
    throwError "rbAtL"
  unless ← callsOk run2 `Risch.AlgC.M2.rbFactorS [`Risch.AlgC.M2.prinOfKP, `Risch.AlgC.M2.memoMapM]
      [`Risch.AlgC.M2.prinOfK] do throwError "rbFactorS"
  unless ← callsOk runK1 `Risch.AlgC.M3.rbFactorLS [`Risch.AlgC.M3.prinOfK3P, `Risch.AlgC.M2.memoMapM]
      [`Risch.AlgC.M3.prinOfK3] do throwError "rbFactorLS"

-- §29.12, §29.18: the signed bodies' compiled code calls prinOfKF / prinOfK3F / remBlocksF
#guard_msgs in #eval do
  unless ← callsOk run2 `Risch.AlgC.M2.rbFactor [`Risch.AlgC.M2.prinOfKF] [`Risch.AlgC.M2.prinOfK] do
    throwError "rbFactor"
  unless ← callsOk runK1 `Risch.AlgC.M3.rbFactor3 [`Risch.AlgC.M3.prinOfK3F] [`Risch.AlgC.M3.prinOfK3] do
    throwError "rbFactor3"
  unless ← callsOk runK1 `Risch.AlgC.M3.rbFactorL [`Risch.AlgC.M3.prinOfK3F] [`Risch.AlgC.M3.prinOfK3] do
    throwError "rbFactorL"
  for (mod, c) in [(run2, `Risch.AlgC.M2.rbBranch2), (run2, `Risch.AlgC.M2.ratTail2),
      (runK1, `Risch.AlgC.M3.ratTail3), (runK1, `Risch.AlgC.M3.rbBranchL)] do
    unless ← callsOk mod c [`Risch.AlgC.M2.remBlocksF] [`Risch.AlgC.M2.remBlocks] do throwError m!"{c}"

def prinKFast : Name := `Risch.AlgC.M2.RB.PrinKFast
def prinK3Fast : Name := `Risch.AlgC.M3.PrinK3Fast

-- c1, c2 (§29.20): `prinOfKP` / `prinOfK3P` build the `x`-powers once (`supPreX`), take each monomial column from
-- them (`condMonoK`), and check with the shared `y`-powers (`checkPrinRestP`, not `checkPrinRest`); a column reads
-- its `x`-power (`xpowAt`) without evaluating Horner (`sevalQ`) itself
#guard_msgs in #eval do
  unless ← callsOk prinKFast `Risch.AlgC.M2.prinOfKP
      [`Risch.AlgC.M2.supPreX, `Risch.AlgC.M2.condMonoK, `Risch.AlgC.M2.checkPrinRestP]
      [`Risch.GC.K.checkPrinRest, `Risch.AlgC.M2.condAllK] do throwError "prinOfKP"
  unless ← callsOk prinK3Fast `Risch.AlgC.M3.prinOfK3P
      [`Risch.AlgC.M2.supPreX, `Risch.AlgC.M2.condMonoK, `Risch.AlgC.M2.checkPrinRestP]
      [`Risch.GC.K.checkPrinRest, `Risch.AlgC.M2.condAllK] do throwError "prinOfK3P"
  unless ← callsOk prinKFast `Risch.AlgC.M2.monoCol [`Risch.AlgC.M2.xpowAt]
      [`Risch.GC.sevalQ] do throwError "monoCol"

-- fastpow F1 (the lead, 2026-12-22): `Frac`'s field powers call the gcd-free `powH` (compiled as `powHM`, F2) and
-- `zpowH`, not `npowRec`/`zpowRec` over the reducing product (every `^` on `Lvl` goes through these fields: `levelDataK` uses `Frac.instField`)
#guard_msgs in #eval do
  unless ← callsOk `Risch.Tower.Frac `Risch.Frac.instField [`Risch.Frac.powHM, `Risch.Frac.zpowH]
      [`npowRec, `zpowRec] do throwError "Frac.instField"
-- and `FQ`'s (`Risch.FF.Field`): `npowSq` (repeated squaring), not the linear `FQpair.npow`
#guard_msgs in #eval do
  unless ← callsOk `Risch.FF.Field `Risch.FF.FQ.instField [`Risch.FF.FQpair.npowSq]
      [`Risch.FF.FQpair.npow] do throwError "FQ.instField"
-- fastpow F3: the builder's order (`visitOrder`, which the re-check's `buildC` also runs) calls `powRatioD`
#guard_msgs in #eval do
  unless ← callsOk `Risch.Build.Builder `Risch.Build.visitOrder [`Risch.Build.powRatioD]
      [`Risch.Build.powRatio] do throwError "visitOrder"
-- fastpow F4: Hermite's `hlist` calls `hinnerF` (the Bézout pair once), not `hinner`
#guard_msgs in #eval do
  unless ← callsOkExact `Risch.Monomial.HermiteReduce `Risch.Poly.hlist [`Risch.Poly.hinnerF]
      [`Risch.Poly.hinner] do throwError "hlist"
-- fastpow F2: `Frac`'s field powers reach `powHM` (monomials raised directly), not `powH` itself
#guard_msgs in #eval do
  unless ← callsOkExact `Risch.Tower.Frac `Risch.Frac.zpowH [`Risch.Frac.powHM] [`Risch.Frac.powH] do
    throwError "zpowH"
  unless ← callsOkExact `Risch.Tower.Frac `Risch.Frac.instPowH [`Risch.Frac.powHM] [`Risch.Frac.powH] do
    throwError "instPowH"

/-! ### Controls -/

-- the check rejects a false claim about the library's IR: `rbAt` does not call the slow `rbFactor`
#guard_msgs in #eval do
  if ← callsOk run2 `Risch.AlgC.M2.rbAt [`Risch.AlgC.M2.rbFactor] [`Risch.AlgC.M2.rbFactorS] then
    throwError "control: rbAt"

-- ... nor a false claim about the power fields: `Frac.instField` does not call `npowRec`
#guard_msgs in #eval do
  if ← callsOk `Risch.Tower.Frac `Risch.Frac.instField [`npowRec] [] then
    throwError "control: Frac.instField"

-- `callsOkExact` rejects a direct call: `hlist` calls `hinnerF` itself
#guard_msgs in #eval do
  if ← callsOkExact `Risch.Monomial.HermiteReduce `Risch.Poly.hlist [] [`Risch.Poly.hinnerF] then
    throwError "control: hlist exact"

/-! The fast version after its caller -/

@[noinline] def slowT (n : Nat) : Nat := (List.range n).length
def callerT (n : Nat) : Nat := slowT n + 1
@[noinline] def fastT (n : Nat) : Nat := n
@[csimp] theorem slowT_eq : @slowT = @fastT := by funext n; simp [slowT, fastT]
def callerT2 (n : Nat) : Nat := slowT n + 2

/-- The calls in this file's own compiled code (`callerT`, `callerT2`). -/
def ownCalls (n : Name) : CoreM (List Name) := do
  match IR.findEnvDecl (← getEnv) n with
  | some (.fdecl (body := b) ..) => return (bodyCallees b).map baseName
  | _ => return []

-- the caller compiled before the theorem still calls the slow version (the check fails on it) ...
#guard_msgs in #eval do
  let cs ← ownCalls `Risch.Test.C7aCsimpCalls.callerT
  unless cs.contains `Risch.Test.C7aCsimpCalls.slowT && !cs.contains `Risch.Test.C7aCsimpCalls.fastT do
    throwError "control: callerT"
-- ... and one compiled after it calls the fast version
#guard_msgs in #eval do
  let cs ← ownCalls `Risch.Test.C7aCsimpCalls.callerT2
  unless cs.contains `Risch.Test.C7aCsimpCalls.fastT && !cs.contains `Risch.Test.C7aCsimpCalls.slowT do
    throwError "control: callerT2"

/-! The column with `List.getD` (c1's first version): its default argument, Horner's `sevalQ`, is evaluated on every
call, and the check on `monoCol` finds that call here -/

def monoColEager {K : Type} [Field K] [DecidableEq K] {W : Type} (w : Risch.GC.K.PlaceWK K W)
    (yp xp : List (List (CompPoly.CPolynomial K))) (t i j : ℕ) : List K :=
  let T := Risch.AlgC.M2.placeT w
  let num := Risch.GC.smul' w.μ T (xp.getD j (Risch.GC.sevalQ w.μ T (Risch.GC.pXK ^ j) (w.xs T))) (yp.getD i [])
  (List.range t).flatMap fun k => Risch.GC.resCoords w.μ (Risch.GC.lget num k)

#guard_msgs in #eval do
  let cs := (← ownCalls `Risch.Test.C7aCsimpCalls.monoColEager) ++
    (← ownCalls `Risch.Test.C7aCsimpCalls.monoColEager._redArg)
  unless cs.contains `Risch.GC.sevalQ do throwError "control: monoColEager"

end Risch.Test.C7aCsimpCalls
