import Risch.ParamFront.Run

/-!
# ADR 0044 (the parametric front end): an answer on a two-log tower over `ℚ(c)` (review L-5)

The review (L-5) found that the 74 answered corpus entries all have one log generator (`n = 1`).
`∫ log x / (x · log(x + c)) dx` builds a tower with two log generators over `QT 0 = ℚ(c)`
(`log x`, `log(x + c)`) and is answered `notElementary` (compiled: 9 s; interpreted, this file:
about 65 s). `∫ (log x + log(x + c)) dx` is answered `integral` compiled in 365 s, too slow for a
test file (ADR 0044 § Reach, L-5).
-/

namespace Risch.PF.TestsTwoLog

open Risch Risch.M2I Risch.S2 Risch.PF

def c : ExprK (QT 0) := .cst (cvar 0 0)
def X : ExprK (QT 0) := .x

def kindN {k : ℕ} {e : ExprK (QT k)} : ParamResult e → String
  | .ran _ o _ _ r =>
    match r with
    | .integral .. => s!"integral (n = {o.n})"
    | .notElementary => s!"notElementary (n = {o.n})"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

#guard kindN (integrateP buildS (.mul (.log X) (.inv (.mul X (.log (.add X c)))))) ==
  "notElementary (n = 2)"

end Risch.PF.TestsTwoLog
