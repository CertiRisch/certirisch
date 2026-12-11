import Risch.FF.Canon
import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots
import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn

/-! ADR 0063 step 4 scoping probes (scratch; not in the repository). Phases: cert (the builder and
repOfC) and run (integrateE with the dynamic proposer for the R- inputs; runE for the probes). -/

namespace P36

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x
abbrev E0 := ExprK (FQ 0)
abbrev E1 := ExprK (FQ 1)
def q {k : ℕ} (a : ℤ) (b : ℕ) : ExprK (FQ k) := .cst (((a : ℚ) / b : ℚ) : FQ k)
def X0 : E0 := .x
def X1 : E1 := .x
def e1 : E1 := .exp (q 1 1)
/-- A transcendental constant `c` (the variable of `FQ 1`). -/
def c1 : E1 := .cst (FQ.fvar 1 0)
def ex1 : E1 → E1 := .exp
def lg1 : E1 → E1 := .log
def mm1 : List E1 → E1 | [] => q 1 1 | a :: l => l.foldl .mul a
def e0 : E0 := .exp (q 1 1)
def ee : E0 := .mul e0 e0
def ex : E0 → E0 := .exp
def lg : E0 → E0 := .log
def mm : List E0 → E0 | [] => q 1 1 | a :: l => l.foldl .mul a

def p (k : ℕ) (i : ℕ) : ExprK (FQ k) :=
  .cst (FQ.fvar k ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)


def rc : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog"
  | .outOfScope w => s!"outOfScope {w}" | .internal w => s!"internal {w}"
def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def resK {k : ℕ} {rep : FQRep} {e : ExprK (FQ k)} : ResultE rep e → String
  | .viaP _ _ _ r => "viaP " ++ kind r | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r | .ranAbsW _ _ _ _ _ _ r => "absW " ++ kind r
  | .ranGenW _ _ _ _ r => "genW " ++ kind r | .ranRel .. => "rel"
  | .refused (.builder w) => "refused builder " ++ rc w | .refused (.unchecked m) => "refused unchecked " ++ m
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"
def cert {k : ℕ} (e : ExprK (FQ k)) : String :=
  let cf := cfFQ repT k (nEL e)
  match (towerBuilderFQ k).build repT e with
  | .error w => "builderErr " ++ rc w
  | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
    | .error _ => "unchecked"
    | .ok o => s!"hasW={c.hasW} desc={o.descent.isSome} len={o.ledger.length} free={ledgerFreeB cf c.ledger}"
def go {k : ℕ} (id : String) (e : ExprK (FQ k)) : IO Unit := do
  let t0 ← IO.monoMsNow
  let c := cert e
  IO.println s!"CERT\t{id}\t{sfIn e}\t{c}\t{(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
  let t1 ← IO.monoMsNow
  let r := resK (integrateE DY (fun _ _ _ => []) zrNone ptNone true (towerBuilderFQ k) repT e)
  IO.println s!"RUN\t{id}\t{r}\t{(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush

set_option maxHeartbeats 2000000
def pr0 : IO Unit := go "I1-log2" (((.add (.log .x) (.exp (.add (.mul .x (.log (.mul (q 2 1) .x))) (.neg (.mul .x (.log (q 2 1)))))))) : ExprK (FQ 0))
def pr1 : IO Unit := go "I2-xlog3" (((.exp (.mul (.log (q 3 1)) (.log .x)))) : ExprK (FQ 0))
def pr2 : IO Unit := go "I3-e" (((.add (.add (.exp (.add .x (q 1 1))) (.exp (.zpow .x 2))) (.exp (.exp (.add (.zpow .x 2) .x))))) : ExprK (FQ 0))
def pr3 : IO Unit := go "I4-log2log3" (((.add (.exp (.mul (.log (q 2 1)) (.log .x))) (.exp (.mul (.log (q 3 1)) (.log .x))))) : ExprK (FQ 0))
def pr4 : IO Unit := go "I5-eex+c" (((.exp (.add (.exp .x) c1))) : ExprK (FQ 1))
def pr5 : IO Unit := go "I6-l2-c" (((.mul (.add (.log (q 2 1)) (.neg c1)) (.exp (.exp .x)))) : ExprK (FQ 1))
def pr6 : IO Unit := go "I7-root" (((.exp (.add (.mul (q 1 2) (.log (.add .x (.log (q 2 1))))) (.mul (q 1 2) (.log (.add .x c1)))))) : ExprK (FQ 1))
def pr7 : IO Unit := go "I8-root0" (((.exp (.add (.mul (q 1 2) (.log (.add .x (.log (q 2 1))))) (.mul (q 1 2) (.log (.add .x (.log (q 3 1)))))))) : ExprK (FQ 0))
def pr8 : IO Unit := go "W1-halflogx-ex" (((.exp (.add (.mul (q 1 2) (.log .x)) (.exp .x)))) : ExprK (FQ 0))
def pr9 : IO Unit := go "W2-halfloglog" (((.exp (.mul (q 1 2) (.log (.log .x))))) : ExprK (FQ 0))
def pr10 : IO Unit := go "W3-sf-halflog" (((.exp (.mul (q 1 2) (.log (.add .x (q 1 1)))))) : ExprK (FQ 0))
def prW0 : IO Unit := go "W4-eW" (((.add .x (.exp (.mul (q 1 2) (.log (.zpow .x 2)))))) : ExprK (FQ 0))
def prW1 : IO Unit := go "W5-eW-ex" (((.exp (.add (.mul (q 1 2) (.log (.zpow .x 2))) (.exp .x)))) : ExprK (FQ 0))
def prW2 : IO Unit := go "W6-eW-loglog" (((.exp (.mul (q 1 2) (.log (.zpow (.log .x) 2))))) : ExprK (FQ 0))
def prW3 : IO Unit := go "W7-eW-nest" (((.add (.log .x) (.exp (.mul (q 1 2) (.log (.zpow (.log .x) 2)))))) : ExprK (FQ 0))
def table : List (String × IO Unit) := [
  ("I1-log2", pr0),
  ("I2-xlog3", pr1),
  ("I3-e", pr2),
  ("I4-log2log3", pr3),
  ("I5-eex+c", pr4),
  ("I6-l2-c", pr5),
  ("I7-root", pr6),
  ("I8-root0", pr7),
  ("W1-halflogx-ex", pr8),
  ("W2-halfloglog", pr9),
  ("W3-sf-halflog", pr10),
  ("W4-eW", prW0),
  ("W5-eW-ex", prW1),
  ("W6-eW-loglog", prW2),
  ("W7-eW-nest", prW3)]
end P36

def main (args : List String) : IO Unit := do
  for (n, a) in P36.table do
    if args.isEmpty || args.contains n then a
