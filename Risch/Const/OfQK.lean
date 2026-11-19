import Risch.Const.IntCheckK

/-!
# ADR 0039 M2: the `ℚ` instance (S10c's dispatch, `ofQ_sound`, `ofQ_total`)

On a log tower `risch`'s run (`runUW`) is `runX` (`runUW_logTower`), so with `runXK_ofQ` and
`checkTowerIntegralK_ofQ` (proved, Part 2) `rischK₀` at `ℚ` is `risch` (S10c).
-/

namespace Risch.S2

open Risch Risch.Run Risch.Exp Risch.P11b Risch.B1

/-- On a log tower, the run with any family is `runX` (the `isLogB` branch of `runUW`). -/
theorem runUW_logTower (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → T.IsLogTower →
    (f : Lvl n) → runUW orc T f = ofRunResG (runX T f)
  | 0, .base, _, _ => rfl
  | _, .snoc T' (.log u hu), hT, f => by
    have hb : T'.isLogB = true := (Tower.isLogB_iff T').mpr hT
    simp only [runUW, hb, ↓reduceIte]
  | _, .snoc _ (.exp _), hT, _ => absurd hT (by simp [Tower.IsLogTower, TowerK.IsLogTower])

end Risch.S2
