import Risch.ParamFront.Run
import Risch.Build.Integrate

/-!
# ADR 0044 (the parametric front end, signed off 2026-11-20): the run's answers

Appendix B, part a: honest answers (`integral`, `notElementary`), refusals, degenerate inputs
(checklist item 2), and conservativity at parameter-free inputs against `integrateExpr` (item 11).
`QT 0`, and `QT 1` at the base only (cost: ADR 0039 §17.3, ADR 0044 § Reach).
-/

namespace Risch.PF.Tests

open Risch Risch.M2I Risch.S2 Risch.PF

abbrev E0 := ExprK (QT 0)
abbrev E1 := ExprK (QT 1)
/-- The parameter `c` of `QT 0 = ℚ(c)`. -/
def c : E0 := .cst (cvar 0 0)
def q (r : ℚ) : E0 := .cst (r : QT 0)
def X : E0 := .x
def a1 : E1 := .cst (cvar 1 0)
def b1 : E1 := .cst (cvar 1 1)

def kind {k : ℕ} {e : ExprK (QT k)} : ParamResult e → String
  | .ran _ _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

/-- The run with the untrusted producer `buildS`. -/
def run {k : ℕ} (e : ExprK (QT k)) : String := kind (integrateP buildS e)

/-! ### Honest answers -/

-- `integral` (log tower over `ℚ(c)`; the log part over `ℚ(c)`, and a root sum for `x² + c`)
#guard run (.mul X (.log (.mul c X))) == "integral"
#guard run (.mul c (.inv X)) == "integral"
#guard run (.inv (.add (.zpow X 2) c)) == "integral"
#guard run (.mul (.zpow X 2) (.zpow (.log (.mul c X)) 2)) == "integral"
-- `notElementary` (S10a with `dyn_sound`): `∫ dx/log(cx)` (li) and `∫ log(x + c)/x` (dilog)
#guard run (.inv (.log (.mul c X))) == "notElementary"
#guard run (.mul (.log (.add X c)) (.inv X)) == "notElementary"
-- `QT 1` at the base: `∫ a·b·x`
#guard run (.mul (.mul a1 b1) .x) == "integral"

/-! ### Refusals (claim nothing) -/

-- an exp step: S2b's
#guard run (.exp (.mul c X)) == "refused: an exp step (S2b)"
-- a new constant `log c` (`log(cx) − log x`, `log c · x`): the producer offers nothing
#guard run (.add (.log (.mul c X)) (.neg (.log X))) == "refused: no representation offered"
#guard run (.mul (.log c) X) == "refused: no representation offered"

/-! ### Degenerate inputs (checklist item 2) -/

#guard run (q 0) == "integral"
#guard run c == "integral"
#guard run (.mul (.add c (.neg c)) (.log X)) == "integral"
-- a repeated factor
#guard run (.inv (.zpow (.add X c) 2)) == "integral"
-- the parameter only in a log's argument, squared
#guard run (.mul (.zpow (.log (.mul c X)) 2) (.inv X)) == "integral"
-- `log 0` and `1/0` are undefined: the producer offers nothing, the run refuses
#guard run (.log (q 0)) == "refused: no representation offered"
#guard run (.inv (.add c (.neg c))) == "refused: no representation offered"

/-! ### Conservativity at parameter-free inputs (checklist item 11): the same verdict as
`integrateExpr` (ADR 0008) on the corresponding `Expr` -/

def ofE : Risch.Build.Expr → E0
  | .x => .x
  | .rat r => .cst (r : QT 0)
  | .add a b => .add (ofE a) (ofE b)
  | .mul a b => .mul (ofE a) (ofE b)
  | .neg a => .neg (ofE a)
  | .inv a => .inv (ofE a)
  | .zpow a k => .zpow (ofE a) k
  | .exp a => .exp (ofE a)
  | .log a => .log (ofE a)

def vE (e : Risch.Build.Expr) : String :=
  match Risch.Build.integrateExpr e with
  | .ran _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report .. => "report"
  | .failed _ => "failed"

#guard run (ofE (.mul .x (.log .x))) == vE (.mul .x (.log .x))
#guard run (ofE (.inv (.log .x))) == vE (.inv (.log .x))
#guard run (ofE (.mul (.log (.add .x (.rat 1))) (.inv .x))) ==
  vE (.mul (.log (.add .x (.rat 1))) (.inv .x))
#guard run (ofE (.inv (.add (.zpow .x 2) (.rat 1)))) == vE (.inv (.add (.zpow .x 2) (.rat 1)))

end Risch.PF.Tests
