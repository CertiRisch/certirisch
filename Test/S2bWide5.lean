import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn
import Risch.FF.Canon

/-!
# ADR 0051 known debt 27, steps 3–4: the widened scope's probes (5 of 5)

Inputs that the two exp narrowings excluded before `S2bInR` v4 (the 2026-12-07 nested probes, and the
2026-12-09 probes `W*` aimed at the first narrowing), with the builder's certificate
`(hasW, descent, ledger length, ledgerFreeB)` and, over `FQ 0`, `runE`'s answer, as observed on
2026-12-09 with option (S) (identical to the builder before it). For an in-scope input the certificate
has no witness generator and a free ledger, as `buildFQ_ledgerFree` says. `W17`, `W18` are degenerate
controls (products equal to `1`) outside `sfIn`. Each file is measured at under 120 s; `t_A8`, `t_B3`,
`t_E2`, `t_B2`, `t_B4` (each near or over 120 s alone before the FQ fixes (A), (A′)) are guarded in
`Test/S2bSlow1.lean` and `Test/S2bSlow2.lean`.
-/

namespace Risch.S2b.TestsWide5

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

def t_B6 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 (ex e0)), lg (mm [X0, ex e0, ex ee]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_B6 == true
#guard cert t_B6 == some (false, false, 3, true)
#guard runEKind t_B6 == "gen integral"

def t_D5 : E1 := (mm1 [ex1 e1, ex1 (.mul (q 2 1) e1), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 c1)), ex1 (.mul c1 (q 1 2)), ex1 X1])
#guard inScope t_D5 == true
#guard cert t_D5 == some (false, false, 3, true)

def t_D6 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), ex1 (.mul e1 (q 1 2)), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 (.add e1 c1))), ex1 (.mul c1 (q 1 2)), ex1 e1])
#guard inScope t_D6 == true
#guard cert t_D6 == some (false, false, 3, true)

def t_D7 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_D7 == true
#guard cert t_D7 == some (false, false, 3, true)
#guard runEKind t_D7 == "gen integral"

def t_E3 : E0 := (mm [ex e0, ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2))])
#guard inScope t_E3 == true
#guard cert t_E3 == some (false, false, 3, true)
#guard runEKind t_E3 == "gen integral"

def t_E4 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 (.add e1 c1))), ex1 (.mul c1 (q 1 2)), ex1 e1])
#guard inScope t_E4 == true
#guard cert t_E4 == some (false, false, 3, true)

/-- exp(x+e)·exp(x) -/
def w_W04 : E0 := mm [ex (.add X0 e0), ex X0]
#guard inScope w_W04 == true
#guard cert w_W04 == some (false, false, 2, true)
#guard runEKind w_W04 == "gen integral"

/-- exp(x+e)·exp(e) -/
def w_W05 : E0 := mm [ex (.add X0 e0), ex e0]
#guard inScope w_W05 == true
#guard cert w_W05 == some (false, false, 2, true)
#guard runEKind w_W05 == "gen integral"

/-- exp(e^e)·exp(e)·exp(x) -/
def w_W09 : E0 := mm [ex (ex e0), ex e0, ex X0]
#guard inScope w_W09 == true
#guard cert w_W09 == some (false, false, 3, true)
#guard runEKind w_W09 == "gen integral"

/-- exp(2x+e)·exp(x+e/2) -/
def w_W11 : E0 := mm [ex (.add (.mul (q 2 1) X0) e0), ex (.add X0 (.mul e0 (q 1 2)))]
#guard inScope w_W11 == true
#guard cert w_W11 == some (false, true, 1, true)
#guard runEKind w_W11 == "abs integral"

/-- exp(x+e)·exp(x+e²)·exp(e)·exp(e²) -/
def w_W12 : E0 := mm [ex (.add X0 e0), ex (.add X0 ee), ex e0, ex ee]
#guard inScope w_W12 == true
#guard cert w_W12 == some (false, false, 3, true)
#guard runEKind w_W12 == "gen integral"

/-- FQ1 exp(x+c)·exp(x+e^c)·exp(e^c) -/
def w_W22 : E1 := mm1 [ex1 (.add X1 c1), ex1 (.add X1 (ex1 c1)), ex1 (ex1 c1)]
#guard inScope w_W22 == true
#guard cert w_W22 == some (false, false, 2, true)

/-- exp(x·e)·exp(−x·e) -/
def w_W17 : E0 := mm [ex (.mul X0 e0), ex (.neg (.mul X0 e0))]
#guard inScope w_W17 == false
#guard cert w_W17 == some (false, false, 1, true)
#guard runEKind w_W17 == "gen integral"

/-- exp(x·e^{1/2}·e^{1/2})·exp(−x·e) -/
def w_W18 : E0 := mm [ex (mm [X0, ex (q 1 2), ex (q 1 2)]), ex (.neg (.mul X0 e0))]
#guard inScope w_W18 == false
#guard cert w_W18 == some (false, false, 1, true)
#guard runEKind w_W18 == "gen integral"

end Risch.S2b.TestsWide5
