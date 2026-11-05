import Risch.Exp.Driver
import Risch.Run.Question
import Risch.Exp.Spec.DriverDefs

/-!
# P11b: the oracle on every regular tower (decision 6; statements v4, signed off 2026-11-05)

`OracleCorrectAll` widens P11-iff's `OracleCorrect` (which constrains the oracle only on
`IsLogBelowExp` prefixes) to every regular tower: P11b consults the oracle at exp levels over
log-over-exp prefixes (review H-1 of the P11b design).
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run
open scoped Differential

/-- **The oracle is correct on every regular tower** (signed off, statements v4). -/
def OracleCorrectAll (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

theorem OracleCorrectAll.toOracleCorrect {orc : ElemOracleFam} (h : OracleCorrectAll orc) :
    OracleCorrect orc := fun T _ hreg η α hη => h T hreg η α hη

end Risch.P11b
