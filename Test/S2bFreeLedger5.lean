import Risch.S2b.FreeRun
import Risch.S2b.IntegrateESound
import Risch.FF.Canon

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's probe inputs (5 of 5)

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

namespace Risch.S2b.TestsFL5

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


/-- G7 FQ1 log(x e^c)exp(2c)exp(x+c)exp(x+c+1)exp(1/2)exp(c) (65755 ms measured). -/
def t_G7 : E1 := (mm1 [lg1 (.mul X1 (ex1 c1)), ex1 (.mul (q 2 1) c1), ex1 (.add X1 c1), ex1 (.add (.add X1 c1) (q 1 1)), ex1 (q 1 2), ex1 c1])
#guard inScope t_G7 == true
#guard (cert t_G7).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G7 == some (false, false, 2, true)

/-- G8 FQ1 exp(2c)exp(x+c)exp(x+c+1)exp(1/2)log(x e^c) (6506 ms measured). -/
def t_G8 : E1 := (mm1 [ex1 (.mul (q 2 1) c1), ex1 (.add X1 c1), ex1 (.add (.add X1 c1) (q 1 1)), ex1 (q 1 2), lg1 (.mul X1 (ex1 c1))])
#guard inScope t_G8 == true
#guard (cert t_G8).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G8 == some (false, false, 2, true)

/-- N1 e*exp(2e)*exp(e)*exp(1/2)*exp(x) (405 ms measured). -/
def t_N1 : E0 := (mm [e0, ex (.mul (q 2 1) e0), ex e0, ex (q 1 2), ex X0])
#guard inScope t_N1 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 2, true)

/-- N2 exp(2e)*exp(e*e)*exp(e*e/2)*exp(1/2)*exp(x^2) (407 ms measured). -/
def t_N2 : E0 := (mm [ex (.mul (q 2 1) e0), ex ee, ex (.mul ee (q 1 2)), ex (q 1 2), ex (.mul X0 X0)])
#guard inScope t_N2 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- N3 exp(e/2)*exp(e)*exp(1/2)*exp(e^{1/2})*exp(x) (425 ms measured). -/
def t_N3 : E0 := (mm [ex (.mul e0 (q 1 2)), ex e0, ex (q 1 2), ex (ex (q 1 2)), ex X0])
#guard inScope t_N3 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- N4 exp(exp 2)*exp(e*e)*exp(1/2)*exp(x) (402 ms measured). -/
def t_N4 : E0 := (mm [ex (ex (q 2 1)), ex ee, ex (q 1 2), ex X0])
#guard inScope t_N4 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 2, true)

/-- N5 exp(2e)*exp(e^e)*exp(e)*exp(e^e/2)*exp(1/2)*exp(x) (419 ms measured). -/
def t_N5 : E0 := (mm [ex (.mul (q 2 1) e0), ex (ex e0), ex e0, ex (.mul (ex e0) (q 1 2)), ex (q 1 2), ex X0])
#guard inScope t_N5 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- N6 exp(2e)*exp(e+e*e)*exp(e*e/2)*exp(e)*exp(x) (309 ms measured). -/
def t_N6 : E0 := (mm [ex (.mul (q 2 1) e0), ex (.add e0 ee), ex (.mul ee (q 1 2)), ex e0, ex X0])
#guard inScope t_N6 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- N7 exp(2e)*exp(e+1/3)*exp(e+e*e)*exp(e*e/2)*exp(e)*exp(x) (426 ms measured). -/
def t_N7 : E0 := (mm [ex (.mul (q 2 1) e0), ex (.add e0 (q 1 3)), ex (.add e0 ee), ex (.mul ee (q 1 2)), ex e0, ex X0])
#guard inScope t_N7 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- N8 exp(2 exp(1/2))*exp(exp(1/2)+exp(1/2)^2)*exp(exp(1/2)^2/2)*exp(exp(1/2))*exp(x) (380 ms measured). -/
def t_N8 : E0 := (mm [ex (.mul (q 2 1) (ex (q 1 2))), ex (.add (ex (q 1 2)) (.mul (ex (q 1 2)) (ex (q 1 2)))), ex (.mul (.mul (ex (q 1 2)) (ex (q 1 2))) (q 1 2)), ex (ex (q 1 2)), ex X0])
#guard inScope t_N8 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

end Risch.S2b.TestsFL5
