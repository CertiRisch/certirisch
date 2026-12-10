import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn
import Risch.FF.Canon

/-!
# ADR 0051: the five slow probes, as tests (1 of 2)

`t_A8`, `t_B3`, `t_E2`, `t_B4` and `t_B2` were kept as comments in `Test/S2bFreeLedger1.lean`
(100–300 s each, interpreted). With the FQ performance fixes (A) and (A′) (the `@[csimp]` fast paths
in `Risch/Rational/FastDiv.lean`) each takes 14–25 s, so they are tests again (the lead, 2026-12-10).
Each gets the builder's certificate `(hasW, descent, ledger length, ledgerFreeB)` and `runE`'s answer
over `FQ 0`, as observed on 2026-12-10, identical before and after the fixes. The representative
is route A's lawful `repCanon`.
-/

namespace Risch.S2b.TestsSlow1

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b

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
def cert {k : ℕ} (e : ExprK (FQ k)) : Option (Bool × Bool × ℕ × Bool) :=
  let cf := cfFQ repT k (nEL e)
  match (towerBuilderFQ k).build repT e with
  | .error _ => none
  | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
    | .error _ => none
    | .ok o => some (c.hasW, o.descent.isSome, o.ledger.length, ledgerFreeB cf c.ledger)
def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def runEKind (e : E0) : String :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ _ _ r => "viaP " ++ kind r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r
  | .ranAbsW .. => "absW" | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"

def inScope {k : ℕ} (e : ExprK (FQ k)) : Bool := sfIn e && !expArgHasLog e

/-- A8 exp(2e)log(x e^x e)log(x e e^{e^2})exp(e^2/2)exp(e). -/
def t_A8 : E0 := (mm [ex (.mul (q 2 1) e0), lg (mm [X0, ex X0, e0]), lg (mm [X0, e0, ex ee]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_A8 == true
#guard cert t_A8 == some (false, false, 3, true)
#guard runEKind t_A8 == "gen integral"

/-- B3 exp(e)log(x e^x e)log(x e e^{e^2})exp(2e)exp(e^2/2). -/
def t_B3 : E0 := (mm [ex e0, lg (mm [X0, ex X0, e0]), lg (mm [X0, e0, ex ee]), ex (.mul (q 2 1) e0), ex (.mul ee (q 1 2))])
#guard inScope t_B3 == true
#guard cert t_B3 == some (false, false, 3, true)
#guard runEKind t_B3 == "gen integral"

/-- E2 exp(2e)exp(x)log(xe)log(x e^{e+e^2})exp(e^2/2)exp(e). -/
def t_E2 : E0 := (mm [ex (.mul (q 2 1) e0), ex X0, lg (.mul X0 e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_E2 == true
#guard cert t_E2 == some (false, false, 3, true)
#guard runEKind t_E2 == "gen notElementary"

end Risch.S2b.TestsSlow1
