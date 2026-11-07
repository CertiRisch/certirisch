import Risch.P11b.Spec.Headlines
import Risch.Run.Headline
import Risch.Run.UnknownIff
import Risch.Run.CitedUndecided
import Risch.Run.UnknownLocal

/-!
# P11b: the facts about `risch'` that the switched `risch` uses

From P11b until ADR 0006's switch (2026-11-06) the algorithm `risch` was `risch'` (`runUW expFam`,
its certificate checked). Since the switch, `risch` is `rischV` (`Risch/Structure/Switch.lean`):
`risch'` behind the tower check `checkTower`. The headlines moved with it, as ADR 0006 A3 signed
off. This module keeps the two facts about `risch'` that P11a's headlines need:
* `risch'_eq_rischP11a`: on P11a towers `risch'` is P11a's run (`runUW_of_logBelowExp`);
* `risch'_ne_unknown_of_logTower`: completeness on regular log towers, from P11a's.
-/

namespace Risch

open Risch.Run Risch.Exp Risch.P11b

/-- **On P11a towers `risch'` is P11a's `risch`.** -/
theorem risch'_eq_rischP11a {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (f : Lvl n) :
    risch' T f = rischP11a T f := by
  have e : runUW expFam T f = runU T f := runUW_of_logBelowExp expFam T hT f
  unfold risch' rischP11a
  rw [e]
  cases runU T f <;> rfl

/-- **Completeness on regular log towers**, for `risch'` (from P11a's). -/
theorem risch'_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch' T f ≠ .unknown r := by
  rw [risch'_eq_rischP11a T (Tower.isLogBelowExp_of_isLogTower T hT) f]
  exact rischP11a_ne_unknown_of_logTower T hT hreg f r

end Risch
