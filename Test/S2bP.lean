import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 S2b-P: guards

**Known debt 27's in-scope mechanism (2026-12-07; permanent guard, the lead).** C′ =
`exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)` over `FQ 0` (`e = exp 1`) passes `sfIn`, has no log in
an exp argument, and is in `InTransClass` (checked by hand: every exp algebraic over the field
generated so far lies in it). The builder re-bases position 15 twice through the genE `try1` flip,
takes the `newE` fallback, and gives a ledger that is not free: no descent, `freeE` false, and the
run refuses `notFree` with every proposer. So C-S2 is false on `S2bInR` as first stated; the lead
(2026-12-07) narrows the scope to exclude an x-free exp inside an x-dependent exp's argument.
These guards change when known debt 27 is fixed (an ADR 0055 amendment): the fix must update them
and record the new answers in the ADR.

Controls: the same inputs without the fallback (`exp(e)` before `exp(x+e)`; without `exp(e)`;
without `exp(e²/2)`) give free ledgers.
-/

namespace Risch.S2b.TestsP

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev E := ExprK (FQ 0)
def X : E := .x
def q (r : ℚ) : E := .cst (r : FQ 0)

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

/-- The run's answer kind, with the placeholder relation proposer (no candidates) and `zrNone`. -/
def run (e : E) (pp : PtProp := ptNone) : String :=
  match integrateE DY (fun _ _ _ => []) zrNone pp true (towerBuilderFQ 0) repT e with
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

/-! ## The narrowed scope (signed off 2026-12-07): `expArgHasXFreeExp`'s sanity tests -/

-- C′ and `exp(x·e)` are excluded; `exp(x+1/2)·exp(1/3)`, `exp(x)·exp(e)`, `exp(e)` and
-- `exp(x + exp(x))` (the inner exp mentions `x`) are not
#guard expArgHasXFreeExp eC == true
#guard expArgHasXFreeExp (.exp (.mul X e0)) == true
#guard expArgHasXFreeExp (.mul (.exp (.add X (q (1/2)))) (.exp (q (1/3)))) == false
#guard expArgHasXFreeExp (.mul (.exp X) e0) == false
#guard expArgHasXFreeExp e0 == false
#guard expArgHasXFreeExp (.exp (.add X (.exp X))) == false
-- known debt 27's controls (free ledgers) contain `exp(x+e)`, so the narrowed scope excludes them too
#guard [eC1, eC2, eC3].all fun e => expArgHasXFreeExp e == true

/-! ## The second narrowing (S2b-P2, for sign-off): `xFreeExpArgHasExp`'s sanity tests -/

-- `e^{e}` and `exp(e·e/2)` are excluded; `exp(1/2)`, `e·eˣ`, `exp(x + e)` (an x-dependent argument:
-- the first narrowing's case) and `log 2·e^{x²}` are not; `exp(x + eˣ)` is outside `sfIn` already
#guard xFreeExpArgHasExp (.exp e0) == true
#guard xFreeExpArgHasExp (.exp (.mul ee (q (1/2)))) == true
#guard xFreeExpArgHasExp (.exp (q (1/2))) == false
#guard xFreeExpArgHasExp (.mul e0 (.exp X)) == false
#guard xFreeExpArgHasExp (.exp (.add X e0)) == false
#guard expArgHasXFreeExp (.exp (.add X e0)) == true
#guard xFreeExpArgHasExp (.mul (.log (q 2)) (.exp (.mul X X))) == false
#guard sfIn (.exp (.add X (.exp X)) : E) == false
#guard sfIn (.exp e0 : E) == true
-- the nested probes of 2026-12-07 (no fallback observed) are excluded by it
#guard xFreeExpArgHasExp (.mul (.exp (.mul (q 2) e0)) (.exp (.mul ee (q (1/2))))) == true

end Risch.S2b.TestsP
