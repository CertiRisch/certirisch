import Risch.S2b.FreeRun
import Risch.S2b.IntegrateESound
import Risch.FF.Canon

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's probe inputs (1 of 5)

The 2026-12-07 probes (`~/scratch/s2bp/logarg/`: x-free exps inside log arguments; `nested/`: exps
inside x-free exps' arguments), as test cases of `buildFQ_ledgerFree` (the lead, 2026-12-07). Each
input's scope classification (`sfIn`, `expArgHasLog`: `S2bInR` v4, known debt 27's steps 3–4; before,
also the two exp narrowings) is checked; for an in-scope input the builder's certificate has no witness generator and a free ledger
(`ledgerFreeB`, the run's exact check), as the lemma says. The inputs that were out of scope
before `S2bInR` v4 (an exp inside an x-free exp's argument: the second narrowing) check here only their
classification; their certificates, observed on 2026-12-07 (all with free ledgers and no witness
generator), are recorded in comments, and guarded in `Test/S2bWide*.lean` (known debt 27's steps 3–4; the five slow ones in `Test/S2bSlow1.lean`,
`Test/S2bSlow2.lean`)
where they run in under 120 s.
-/

namespace Risch.S2b.TestsFL1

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


/-- A1 log(x*e*e) (55 ms measured). -/
def t_A1 : E0 := (lg (mm [X0, e0, e0]))
#guard inScope t_A1 == true
#guard (cert t_A1).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_A1 == some (false, false, 1, true)

/-- A2 log(x*exp 2) (39 ms measured). -/
def t_A2 : E0 := (lg (mm [X0, ex (q 2 1)]))
#guard inScope t_A2 == true
#guard (cert t_A2).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_A2 == some (false, false, 1, true)

/-- A3 log(x*e*e)*exp x (4768 ms measured). -/
def t_A3 : E0 := (mm [lg (mm [X0, e0, e0]), ex X0])
#guard inScope t_A3 == true
#guard (cert t_A3).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_A3 == some (false, false, 1, true)

/-- A4 log(x*e*e)+exp x (5029 ms measured). -/
def t_A4 : E0 := (.add (lg (mm [X0, e0, e0])) (ex X0))
#guard inScope t_A4 == true
#guard (cert t_A4).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_A4 == some (false, false, 1, true)

/-- A5 log((x+1)*e)*exp x (4984 ms measured). -/
def t_A5 : E0 := (mm [lg (.mul (.add X0 (q 1 1)) e0), ex X0])
#guard inScope t_A5 == true
#guard (cert t_A5).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_A5 == some (false, false, 1, true)

/-- A6 exp(2e)log(xe)log(x e e^e)exp(e^2/2)exp(e) (1435 ms measured). -/
def t_A6 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (mm [X0, e0, ex e0]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_A6 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- A7 exp(e)exp(2e)log(xe)log(x e e^e)exp(e^2/2) (843 ms measured). -/
def t_A7 : E0 := (mm [ex e0, ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (mm [X0, e0, ex e0]), ex (.mul ee (q 1 2))])
#guard inScope t_A7 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- A8 exp(2e)log(x e^x e)log(x e e^{e^2})exp(e^2/2)exp(e) (132793 ms measured). -/
def t_A8 : E0 := (mm [ex (.mul (q 2 1) e0), lg (mm [X0, ex X0, e0]), lg (mm [X0, e0, ex ee]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_A8 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B1 exp(e/2)log(x*exp e)exp x (6420 ms measured). -/
def t_B1 : E0 := (mm [ex (.mul e0 (q 1 2)), lg (.mul X0 (ex e0)), ex X0])
#guard inScope t_B1 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 2, true)

/-- B2 exp(2e)exp(x)log(x e^x e)exp(e^2/2)exp(e) (47931 ms measured). -/
def t_B2 : E0 := (mm [ex (.mul (q 2 1) e0), ex X0, lg (mm [X0, ex X0, e0]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_B2 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B3 exp(e)log(x e^x e)log(x e e^{e^2})exp(2e)exp(e^2/2) (147588 ms measured). -/
def t_B3 : E0 := (mm [ex e0, lg (mm [X0, ex X0, e0]), lg (mm [X0, e0, ex ee]), ex (.mul (q 2 1) e0), ex (.mul ee (q 1 2))])
#guard inScope t_B3 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B4 exp(2e)exp(e)exp(e^2/2)exp(e/2)log(x e^x e)log(x e^{2e} e^{e^2}) (55305 ms measured). -/
def t_B4 : E0 := (mm [ex (.mul (q 2 1) e0), ex e0, ex (.mul ee (q 1 2)), ex (.mul e0 (q 1 2)), lg (mm [X0, ex X0, e0]), lg (mm [X0, ex (.mul (q 2 1) e0), ex ee])])
#guard inScope t_B4 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B5 log(x e^e e^{e^2})exp(e/2)exp(e^2/2)exp(x) (5732 ms measured). -/
def t_B5 : E0 := (mm [lg (mm [X0, ex e0, ex ee]), ex (.mul e0 (q 1 2)), ex (.mul ee (q 1 2)), ex X0])
#guard inScope t_B5 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B6 exp(2e)log(x e^e)log(x e^e e^{e^2})exp(e^2/2)exp(e) (1531 ms measured). -/
def t_B6 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 (ex e0)), lg (mm [X0, ex e0, ex ee]), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_B6 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B7 exp(e)exp(2e)log(x e^e)log(x e^e e^{e^2})exp(e^2/2)exp(x) (6582 ms measured). -/
def t_B7 : E0 := (mm [ex e0, ex (.mul (q 2 1) e0), lg (.mul X0 (ex e0)), lg (mm [X0, ex e0, ex ee]), ex (.mul ee (q 1 2)), ex X0])
#guard inScope t_B7 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- B8 log(x e^{e/2})log(x e^e)log(x e^{2e})exp(x) (6739 ms measured). -/
def t_B8 : E0 := (mm [lg (.mul X0 (ex (.mul e0 (q 1 2)))), lg (.mul X0 (ex e0)), lg (.mul X0 (ex (.mul (q 2 1) e0))), ex X0])
#guard inScope t_B8 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 2, true)

/-- D1 FQ1 exp(2e)log(xe)log(x e e^c)exp(c/2)exp(e) (3023 ms measured). -/
def t_D1 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), lg1 (.mul X1 e1), lg1 (mm1 [X1, e1, ex1 c1]), ex1 (.mul c1 (q 1 2)), ex1 e1])
#guard inScope t_D1 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- D2 FQ1 exp(c/2)log(x e^c)exp(x) (6463 ms measured). -/
def t_D2 : E1 := (mm1 [ex1 (.mul c1 (q 1 2)), lg1 (.mul X1 (ex1 c1)), ex1 X1])
#guard inScope t_D2 == true
#guard (cert t_D2).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_D2 == some (false, false, 1, true)

/-- D3 FQ1 exp(c/2)exp(c/3)log(x e^c)exp(x) (7149 ms measured). -/
def t_D3 : E1 := (mm1 [ex1 (.mul c1 (q 1 2)), ex1 (.mul c1 (q 1 3)), lg1 (.mul X1 (ex1 c1)), ex1 X1])
#guard inScope t_D3 == true
#guard (cert t_D3).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_D3 == some (false, false, 1, true)

/-- D4 FQ1 log(x e^{c/2})log(x e^{c/3})log(x e^c)exp(x) (9562 ms measured). -/
def t_D4 : E1 := (mm1 [lg1 (.mul X1 (ex1 (.mul c1 (q 1 2)))), lg1 (.mul X1 (ex1 (.mul c1 (q 1 3)))), lg1 (.mul X1 (ex1 c1)), ex1 X1])
#guard inScope t_D4 == true
#guard (cert t_D4).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_D4 == some (false, false, 1, true)

/-- D5 FQ1 exp(e)exp(2e)log(xe)log(x e^c)exp(c/2)exp(x) (8203 ms measured). -/
def t_D5 : E1 := (mm1 [ex1 e1, ex1 (.mul (q 2 1) e1), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 c1)), ex1 (.mul c1 (q 1 2)), ex1 X1])
#guard inScope t_D5 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- D6 FQ1 exp(2e)exp(e/2)log(xe)log(x e^{e+c})exp(c/2)exp(e) (2395 ms measured). -/
def t_D6 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), ex1 (.mul e1 (q 1 2)), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 (.add e1 c1))), ex1 (.mul c1 (q 1 2)), ex1 e1])
#guard inScope t_D6 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- D7 exp(2e)log(x e^{e+e^2})exp(e^2/2)exp(e) (971 ms measured). -/
def t_D7 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_D7 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- D8 exp(1/2)exp(1/3)log(xe)exp(x) (6783 ms measured). -/
def t_D8 : E0 := (mm [ex (q 1 2), ex (q 1 3), lg (.mul X0 e0), ex X0])
#guard inScope t_D8 == true
#guard (cert t_D8).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_D8 == some (false, false, 1, true)

/-- D9 log(x e^{1/2})log(x e^{1/3})log(xe)exp(x^2) (11075 ms measured). -/
def t_D9 : E0 := (mm [lg (.mul X0 (ex (q 1 2))), lg (.mul X0 (ex (q 1 3))), lg (.mul X0 e0), ex (.mul X0 X0)])
#guard inScope t_D9 == true
#guard (cert t_D9).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_D9 == some (false, false, 1, true)

/-- E1 exp(2e)log(xe)log(x e^{e+e^2})exp(e^2/2)exp(e) (3371 ms measured). -/
def t_E1 : E0 := (mm [ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_E1 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- E2 exp(2e)exp(x)log(xe)log(x e^{e+e^2})exp(e^2/2)exp(e) (123040 ms measured). -/
def t_E2 : E0 := (mm [ex (.mul (q 2 1) e0), ex X0, lg (.mul X0 e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2)), ex e0])
#guard inScope t_E2 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- E3 exp(e)exp(2e)log(xe)log(x e^{e+e^2})exp(e^2/2) (2579 ms measured). -/
def t_E3 : E0 := (mm [ex e0, ex (.mul (q 2 1) e0), lg (.mul X0 e0), lg (.mul X0 (ex (.add e0 ee))), ex (.mul ee (q 1 2))])
#guard inScope t_E3 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- E4 FQ1 exp(2e)log(xe)log(x e^{e+c})exp(c/2)exp(e) (2331 ms measured). -/
def t_E4 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), lg1 (.mul X1 e1), lg1 (.mul X1 (ex1 (.add e1 c1))), ex1 (.mul c1 (q 1 2)), ex1 e1])
#guard inScope t_E4 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- E5 FQ1 exp(2e)exp(x)log(x e^{e+c})exp(c/2)exp(e/2) (45109 ms measured). -/
def t_E5 : E1 := (mm1 [ex1 (.mul (q 2 1) e1), ex1 X1, lg1 (.mul X1 (ex1 (.add e1 c1))), ex1 (.mul c1 (q 1 2)), ex1 (.mul e1 (q 1 2))])
#guard inScope t_E5 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

/-- G1 FQ1 log(x e e^c)exp(x+1/2+c/3) (5984 ms measured). -/
def t_G1 : E1 := (mm1 [lg1 (mm1 [X1, e1, ex1 c1]), ex1 (.add (.add X1 (q 1 2)) (.mul c1 (q 1 3)))])
#guard inScope t_G1 == true
#guard (cert t_G1).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G1 == some (false, false, 2, true)

/-- G2 FQ1 log(x e^{1+c})log(x e^{1/2})exp(x+c/2) (8424 ms measured). -/
def t_G2 : E1 := (mm1 [lg1 (.mul X1 (ex1 (.add (q 1 1) c1))), lg1 (.mul X1 (ex1 (q 1 2))), ex1 (.add X1 (.mul c1 (q 1 2)))])
#guard inScope t_G2 == true
#guard (cert t_G2).map (fun c => (c.1, c.2.2.2)) == some (false, true)
#guard cert t_G2 == some (false, false, 2, true)

/-- G3 FQ1 exp(c/2)log(x e^{1+c})exp(x+1/2)exp(e) (34229 ms measured). -/
def t_G3 : E1 := (mm1 [ex1 (.mul c1 (q 1 2)), lg1 (.mul X1 (ex1 (.add (q 1 1) c1))), ex1 (.add X1 (q 1 2)), ex1 e1])
#guard inScope t_G3 == true
-- in scope since `S2bInR` v4 (known debt 27, steps 3–4; was out of scope); observed 2026-12-07: cert = some (false, false, 3, true)

end Risch.S2b.TestsFL1
