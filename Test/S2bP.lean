import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots
import Risch.FF.Canon

/-!
# ADR 0051 S2b-P: guards

**Known debt 27's in-scope mechanism (2026-12-07; permanent guard, the lead).** C′ =
`exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)` over `FQ 0` (`e = exp 1`) passes `sfIn`, has no log in
an exp argument, and is in `InTransClass` (checked by hand: every exp algebraic over the field
generated so far lies in it). Before known debt 27's fix the builder re-based position 15 twice
through the genE `try1` flip, took the `newE` fallback, and gave a ledger that was not free; the
lead (2026-12-07) narrowed the scope. Since the restart alternative (2026-12-09) the ledger is free
and C′ is answered; since steps 3–4 (2026-12-09) it is in scope (`S2bInR` v4). The guards' changes
are recorded in ADR 0051 (rule 14).

Controls: the same inputs without the fallback (`exp(e)` before `exp(x+e)`; without `exp(e)`;
without `exp(e²/2)`) give free ledgers.
-/

namespace Risch.S2b.TestsP

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

abbrev E := ExprK (FQ 0)
def X : E := .x
def q (r : ℚ) : E := .cst (r : FQ 0)

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

/-- The run's answer kind, with the placeholder relation proposer (no candidates) and `zrNone`. -/
def run (e : E) (pp : PtProp := ptNone) : String :=
  match integrateE DY (fun _ _ _ _ _ => []) zrNone pp true (towerBuilderFQ 0) repT e with
  | .viaP .. => "viaP" | .ranAbs .. => "abs" | .ranGen .. => "gen" | .ranAbsW .. => "absW"
  | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"

/-- The builder's certificate: `(hasW, descent, ledger length, ledgerFreeB)`. -/
def cert (e : E) : Option (Bool × Bool × ℕ × Bool) :=
  let cf := cfFQ repT 0 (nEL e)
  match (towerBuilderFQ 0).build repT e with
  | .error _ => none
  | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
    | .error _ => none
    | .ok o => some (c.hasW, o.descent.isSome, o.ledger.length, ledgerFreeB cf c.ledger)

def e0 : E := .exp (q 1)
def ee : E := .mul e0 e0
/-- C′. -/
def eC : E := .mul (.mul (.mul (.mul (.exp (.mul (q 2) e0)) (.exp (.add X e0)))
  (.exp (.add (.add X e0) ee))) (.exp (.mul ee (q (1/2))))) (.exp e0)
/-- Control: `exp(e)` before `exp(x+e)`. -/
def eC1 : E := .mul (.mul (.mul (.mul (.exp (.mul (q 2) e0)) (.exp e0)) (.exp (.add X e0)))
  (.exp (.add (.add X e0) ee))) (.exp (.mul ee (q (1/2))))
/-- Control: without `exp(e)`. -/
def eC2 : E := .mul (.mul (.mul (.exp (.mul (q 2) e0)) (.exp (.add X e0)))
  (.exp (.add (.add X e0) ee))) (.exp (.mul ee (q (1/2))))
/-- Control: without `exp(e²/2)`. -/
def eC3 : E := .mul (.mul (.mul (.exp (.mul (q 2) e0)) (.exp (.add X e0)))
  (.exp (.add (.add X e0) ee))) (.exp e0)

-- C′ is in the original scope's decidable part: `sfIn`, and no log anywhere
#guard sfIn eC && !(eC.subterms.any fun s => match s with | .log _ => true | _ => false)
-- known debt 27, fixed by the restart alternative (ADR 0051, 2026-12-09; rule 14, recorded in the
-- ADR): before, no witness generator, no descent, a 4-entry ledger that is not free, refused
-- `notFree`; now a free 3-entry ledger (the generator rule re-bases instead of the `newE` fallback)
-- and the generic answer
#guard cert eC == some (false, false, 3, true)
#guard run eC == "gen"
#guard run eC (ptFuel 64) == "gen"
-- the controls: free ledgers
#guard [eC1, eC2, eC3].all fun e => match cert e with
  | some (w, _, _, free) => !w && free
  | none => false

/-! ## The scope `S2bInR` v4 (known debt 27 closed, the lead 2026-12-09): no exp narrowing

The two narrowings of S2b-P (2026-12-07) and their predicates are removed. C′, its controls, an
x-free exp inside an x-free exp's argument and `exp(x + e)` are in the scope's decidable part; a
log in an exp's argument still is not, and `exp(x + eˣ)` is outside `sfIn`. -/

def inScope (e : E) : Bool := sfIn e && !expArgHasLog e

#guard [eC, eC1, eC2, eC3].all inScope
#guard inScope (.exp e0)
#guard inScope (.exp (.mul ee (q (1/2))))
#guard inScope (.exp (.add X e0))
#guard inScope (.mul (.log (q 2)) (.exp (.mul X X)))
#guard inScope (.mul (.exp (.mul (q 2) e0)) (.exp (.mul ee (q (1/2)))))
-- controls: outside
#guard !inScope (.exp (.mul X (.log X)))
#guard !inScope (.exp (.add X (.exp X)))
#guard !inScope (.exp (.mul X e0))

end Risch.S2b.TestsP
