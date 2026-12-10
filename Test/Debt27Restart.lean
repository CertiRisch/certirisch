import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots
import Risch.FF.Canon

/-!
# Known debt 27, the restart alternative: a tower-rescale restart (kind `0`)

ADR 0051, the restart alternative (the lead's sign-off, 2026-12-09): the tests must include an input
that triggers a tower rescale or split restart (none of the 46 probes did). `exp(x)·exp(x/2)`: the
second exp's derivative is half of the first generator's, a fractional coefficient on an exp
generator, so pass 1 restarts with a tower rescale (charged `(0, p)`), and pass 2 builds.
Negative control: `exp(x)·exp(2x)` (integral coefficient) builds in one pass with nothing charged.
-/

namespace Risch.TB.Debt27Restart

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

abbrev E := ExprK (FQ 0)
def X : E := .x
def q (r : ℚ) : E := .cst (r : FQ 0)

/-- `(passes, charged)` and whether the build succeeded. -/
def info (e : E) : ℕ × List (ℕ × ℕ) × Bool :=
  let cf := cfFQ repT 0 (nEL e)
  let rn := (loopA cf (e.mapC cf.ι).subterms e.subterms (fuelOf e) {} false BSt.init).2.1
  (rn.passes, rn.charged, match (towerBuilderFQ 0).build repT e with | .ok _ => true | .error _ => false)

/-- `exp(x)·exp(x/2)`: a tower rescale. -/
def eR : E := .mul (.exp X) (.exp (.mul (q (1/2)) X))
/-- Control: `exp(x)·exp(2x)`. -/
def eN : E := .mul (.exp X) (.exp (.mul (q 2) X))

-- a tower rescale (kind `0`) restart, then a finished pass
#guard (info eR).1 == 2
#guard (info eR).2.1.map (·.1) == [0]
#guard (info eR).2.2 == true
-- the control: one pass, nothing charged
#guard info eN == (1, [], true)

end Risch.TB.Debt27Restart
