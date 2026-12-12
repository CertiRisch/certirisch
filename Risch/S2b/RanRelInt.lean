import Risch.S2b.RanRel
import Risch.S2b.ExtendMap
import Risch.S2b.Amalg

/-!
# ADR 0051 S2b-C2: the `ranRel` answer's `integral` meaning (C-S7's `ranRel` `integral` case)

**`ranRel_integral_sound`** (new statement, for the lead's sign-off; the sibling of C1's
`ranRel_notElementary_sound`, with the same hypotheses): a `ranRel` answer whose certificate passed
the relation route's checks, without a witness generator, all of whose parts answered `integral`,
means that `e₀`'s value has an elementary integral over `L` (C-D4's `Holds`, first conjunct), under
`ranRel`'s `Hyp` (its `κ'`, as amended at S2b-C).

The chain: C1's N6–N10 (the ψ-walk, C-D16's sibling, `descend`, `s_jᵖ = κ'(β)`, the split identity
`e₀ = Σ s_jⁱ·ρ₀(fᵢ⁰)`), copied from `ranRel_notElementary_sound`'s proof; the tower's regularity
from an `integral` part; then `ρ₀` extended to `ψ` on `o.T`'s level over `FQ(k+J)` at `κ'`
(`extend_mapF`), each part's certificate read by `ψ` (`hasElementaryIntegral_of_certK`), the sum
by `anyConstants_sum` and H7 (`hasElementaryIntegral_iff_anyConstants`, `L`'s constants `C`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Polynomial
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

/-- An `integral` answer of the run comes from a regular tower. -/
theorem regular_of_integral {m n : ℕ} (Pm : RunParamsE (FQ m)) (hP : Pm.SoundE.{0} checkTowerS)
    (T : TowerK (FQ m) n) (f : LvlK (FQ m) n) {ct : TowerIntegralCertK T f}
    {hct : checkTowerIntegralK T f ct = true}
    (hi : rischK₀E Pm checkTowerS T f = .integral ct hct) : IsRegularTowerK T := by
  unfold rischK₀E at hi
  beta_reduce at hi
  cases hc : checkTowerS T with
  | relation w => rw [hc] at hi; cases hi
  | failed => rw [hc] at hi; cases hi
  | regular => exact hP.check_regular T hc

-- `ranRel_integral_sound` (ADR 0051's one-generator chain) is superseded by ADR 0064 N1-S3 (`Risch/S2b/RanRad.lean`).

end Risch.S2b
