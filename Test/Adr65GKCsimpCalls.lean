import Risch.GK.C6c5.RBK1
import Risch.GK.C4.ReadRes

/-!
# ADR 0065 GK (field-generic class C): the generic run's compiled callers call OPT's fast versions

OPT's speed-ups for the old ℚ run `integrateMCc` (removed in ADR 0065 §28.59) (main `e69a972`) are `@[csimp]` theorems: `Risch/GC/C4/LiftFast.lean`
(`liftWN_eq_F : @liftWN = @liftWNF`) and `Risch/GC/C6c/PrinFast.lean` (`prinOfC_eq_F : @prinOfC = @prinOfCF`). A
`@[csimp]` replaces calls only in code compiled after it is in scope, so every GK module whose compiled definitions call
`prinOfC` or `liftWN` imports both files. This file reads the compiled IR (`Lean.IR.declMapExt`, stored in the
`.olean`s) of each generic caller (with its `_redArg`, lifted lambdas and specializations, following the compiler's
shared helpers), as FRONT's `Test/Adr65C7aCsimpCalls.lean` does, and checks:
- `ratBranchC0K` (`GK/C6c/RatK`), `ratBranchC1K` (`GK/C6c5/RatK1`), `rbFactorC0K` (`GK/C6c/RBK`), `rbFactorC1K`
  (`GK/C6c5/RBK1`) call `prinOfCF` and not `prinOfC`;
- `readInfC` (`GK/C4/Defs`), `liftInfC` (`GK/C4/ReadRes`) call `liftWNF` and not `liftWN`.
Controls: a false claim about the library's IR is rejected; a copy whose fast version and `@[csimp]` come after its
caller, where the check finds the slow call, so the check can fail.
-/

open Lean IR

namespace Risch.Test.GKCsimpCalls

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

def prinF : Name := `Risch.GC.C6c.prinOfCF
def prinS : Name := `Risch.GC.C6c.prinOfC
def liftF : Name := `Risch.GC.C6c.liftWNF
def liftS : Name := `Risch.GC.C6c.liftWN

-- the genus-0 and genus ≥ 1 rational branches and root-block factors call `prinOfCF`, not `prinOfC`
#guard_msgs in #eval do
  for (mod, c) in [(`Risch.GK.C6c.RatK, `Risch.GK.C6c.ratBranchC0K), (`Risch.GK.C6c5.RatK1, `Risch.GK.C6c.ratBranchC1K),
      (`Risch.GK.C6c.RBK, `Risch.GK.C6c.rbFactorC0K), (`Risch.GK.C6c5.RBK1, `Risch.GK.C6c.rbFactorC1K)] do
    unless ← callsOk mod c [prinF] [prinS] do throwError m!"{c}"

-- the reading at infinity's lift calls `liftWNF`, not `liftWN`
#guard_msgs in #eval do
  for (mod, c) in [(`Risch.GK.C4.Defs, `Risch.GK.C4.readInfC), (`Risch.GK.C4.ReadRes, `Risch.GK.C4.liftInfC)] do
    unless ← callsOk mod c [liftF] [liftS] do throwError m!"{c}"

/-! ### Controls -/

-- the check rejects a false claim about the library's IR: `rbFactorC1K` does not call the slow `prinOfC`
#guard_msgs in #eval do
  if ← callsOk `Risch.GK.C6c5.RBK1 `Risch.GK.C6c.rbFactorC1K [prinS] [prinF] then
    throwError "control: rbFactorC1K"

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
  let cs ← ownCalls `Risch.Test.GKCsimpCalls.callerT
  unless cs.contains `Risch.Test.GKCsimpCalls.slowT && !cs.contains `Risch.Test.GKCsimpCalls.fastT do
    throwError "control: callerT"
-- ... and one compiled after it calls the fast version
#guard_msgs in #eval do
  let cs ← ownCalls `Risch.Test.GKCsimpCalls.callerT2
  unless cs.contains `Risch.Test.GKCsimpCalls.fastT && !cs.contains `Risch.Test.GKCsimpCalls.slowT do
    throwError "control: callerT2"

end Risch.Test.GKCsimpCalls
