import Risch.S2b.FreeRun
import Risch.S2b.IntegrateESound
import Risch.FF.Canon

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's probe inputs (4 of 5)

The 2026-12-07 probes (`~/scratch/s2bp/logarg/`: x-free exps inside log arguments; `nested/`: exps
inside x-free exps' arguments), as test cases of `buildFQ_ledgerFree` (the lead, 2026-12-07). Each
input's scope classification (`sfIn`, `expArgHasLog`: `S2bInR` v4, known debt 27's steps 3–4; before,
also the two exp narrowings) is checked; for an in-scope input the builder's certificate has no witness generator and a free ledger
(`ledgerFreeB`, the run's exact check), as the lemma says. The inputs that were out of scope
before `S2bInR` v4 (an exp inside an x-free exp's argument: the second narrowing) check here only their
classification; their certificates, observed on 2026-12-07 (all with free ledgers and no witness
generator), are recorded in comments, and guarded in `Test/S2bWide*.lean` (known debt 27's steps 3–4)
where they run in under 120 s.
-/

namespace Risch.S2b.TestsFL4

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
/-- The headline's scope, as decided on the input. -/
def inScope {k : ℕ} (e : ExprK (FQ k)) : Bool :=
  sfIn e && !expArgHasLog e
/-- The builder's certificate: `(hasW, descent, ledger length, ledgerFreeB)`. -/
def cert {k : ℕ} (e : ExprK (FQ k)) : Option (Bool × Bool × ℕ × Bool) :=
  let cf := cfFQ repT k (nEL e)
  match (towerBuilderFQ k).build repT e with
  | .error _ => none
  | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
    | .error _ => none
    | .ok o => some (c.hasW, o.descent.isSome, o.ledger.length, ledgerFreeB cf c.ledger)


/-- G6 FQ1 exp(x+c/2)log(x e^c e)exp(x+(1+c)/3)exp((1+c)/2) (82429 ms measured). -/
def t_G6 : E1 := (mm1 [ex1 (.add X1 (.mul c1 (q 1 2))), lg1 (mm1 [X1, ex1 c1, e1]), ex1 (.add X1 (.mul (.add (q 1 1) c1) (q 1 3))), ex1 (.mul (.add (q 1 1) c1) (q 1 2))])
#guard inScope t_G6 == true
#guard (cert t_G6).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G6 == some (false, false, 2, true)

end Risch.S2b.TestsFL4
