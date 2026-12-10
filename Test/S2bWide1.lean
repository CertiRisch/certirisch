import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn
import Risch.FF.Canon

/-!
# ADR 0051 known debt 27, steps 3–4: the widened scope's probes (1 of 5)

Inputs that the two exp narrowings excluded before `S2bInR` v4 (the 2026-12-07 nested probes, and the
2026-12-09 probes `W*` aimed at the first narrowing), with the builder's certificate
`(hasW, descent, ledger length, ledgerFreeB)` and, over `FQ 0`, `runE`'s answer, as observed on
2026-12-09 with option (S) (identical to the builder before it). For an in-scope input the certificate
has no witness generator and a free ledger, as `buildFQ_ledgerFree` says. `W17`, `W18` are degenerate
controls (products equal to `1`) outside `sfIn`. Each file is measured at under 120 s; `t_A8`, `t_B3`,
`t_E2`, `t_B2`, `t_B4` (each near or over 120 s alone before the FQ fixes (A), (A′)) are guarded in
`Test/S2bSlow1.lean` and `Test/S2bSlow2.lean`.
-/

namespace Risch.S2b.TestsWide1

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

def t_A6 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (mm [X0, e0, ex e0]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_A6 == true
#guard cert t_A6 == some (false, false, 3, true)
#guard runEKind t_A6 == "gen integral"

def t_A7 : E0 := (mm [ex e0, ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (mm [X0, e0, ex e0]), ex (.mul ee (q 1 2))])
#guard inScope t_A7 == true
#guard cert t_A7 == some (false, false, 3, true)
#guard runEKind t_A7 == "gen integral"

/-- exp(x+e^e)·exp(e^e) -/
def w_W14 : E0 := mm [ex (.add X0 (ex e0)), ex (ex e0)]
#guard inScope w_W14 == true
#guard cert w_W14 == some (false, false, 3, true)
#guard runEKind w_W14 == "gen integral"

/-- exp(x^2+e) -/
def w_W21 : E0 := ex (.add (.mul X0 X0) e0)
#guard inScope w_W21 == true
#guard cert w_W21 == some (false, true, 1, true)
#guard runEKind w_W21 == "abs notElementary"

end Risch.S2b.TestsWide1
