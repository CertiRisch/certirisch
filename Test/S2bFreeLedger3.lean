import Risch.S2b.FreeRun
import Risch.S2b.IntegrateESound
import Risch.FF.Canon

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's probe inputs (3 of 5)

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

namespace Risch.S2b.TestsFL3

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


/-- G5 exp(x+1/2)log(xe)exp(x+1/3)exp(1/5) (76376 ms measured). -/
def t_G5 : E0 := (mm [ex (.add X0 (q 1 2)), lg (.mul X0 e0), ex (.add X0 (q 1 3)), ex (q 1 5)])
#guard inScope t_G5 == true
#guard (cert t_G5).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G5 == some (false, false, 1, true)

end Risch.S2b.TestsFL3
