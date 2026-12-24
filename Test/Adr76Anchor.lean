import Tool.Run

/-!
# ADR 0076 §15 (b′): the anchor

The definitions' guards (each mutant of the signed draft's table fails one), and the tool on the recorded losses: the
interval named, proved as printed where `checkQ` takes the anchor; e^{3x}·arctan(eˣ) keeps the germ form ((b)'s reason).
Each input runs once.
-/

set_option autoImplicit false

namespace Risch.Tool.TestAdr76Anchor

open Risch Risch.Printed Risch.Analytic.QI Risch.Tool

def X : DExpr := .x

/-! ## The definitions -/

#guard AdmQAt 1 (.sin (.log X)) && !AdmQAt 0 (.sin (.log X))                       -- sin(log x): at 1, not at 0
#guard AdmQAt (-5/3) (.cos (.log (.add (.mul (.rat 3) X) (.rat 6))))               -- cos(log(3x + 6)) at −5/3
#guard AdmQAt (-1) (.arctan (.add X (.rat 1))) && !AdmQAt 1 (.arctan (.add X (.rat 1)))  -- arctan(x + 1): 0 only at −1
#guard AdmQAt 1 (.sin (.mul (.zpow X 5) (.log X)))                                -- x⁵·log x at 1
#guard AdmQAt (1/3) (.sin (.exp (.add (.mul (.rat 3) X) (.rat (-1)))))            -- sin(e^{3x−1}) at 1/3
#guard valAt 1 (.log X) == some 0 && valAt 2 (.log X) == none                      -- log at value 1 only
#guard !AdmQAt 0 (.sin (.inv X)) && AdmQAt 1 (.sin (.inv X))                       -- no value at a zero
#guard (segArgs (.sin (.log X))).length == 1 && (segArgs (.arctan X)).length == 1  -- trig, arctan arguments
#guard (segArgs (.mul (.exp X) (.log (.sin X)))).length == 1                       -- … not log arguments
-- out: arctan(eˣ) is never 0 (no anchor); different anchors needed: refused for every candidate
#guard [(-2 : ℚ), -1, 0, 1, 2, 1/3].all fun c => !AdmQAt c (.arctan (.exp X))
#guard [(-1 : ℚ), 0, 1].all fun c => !AdmQAt c (.mul (.sin (.log X)) (.arctan (.add X (.rat 1))))
-- the reduction (proved as `admQ_imp_at0`; a guard on a sample)
#guard [DExpr.sin X, .mul (.exp X) (.sin X), .sin (.sin X), .arctan X].all fun e => !AdmQ e || AdmQAt 0 e

/-! ## The tool's anchor and interval -/

#guard QIRoute.anchorFor (.sin (.log X)) == some (1, some 0, none)
#guard QIRoute.anchorFor (.arctan (.add X (.rat 1))) == some (-1, none, none)
#guard QIRoute.anchorFor (.cos (.log (.add (.mul (.rat 3) X) (.rat 6)))) == some (-5/3, some (-2), none)
#guard QIRoute.anchorFor (.sin X) == some (0, none, none)                          -- AdmQ: today's claim
#guard QIRoute.anchorFor (.mul (.exp (.mul (.rat 3) X)) (.arctan (.exp X))) == none

/-! ## Through the tool (each input once) -/

def o (s : String) := run s
def interval (r : Outcome) : Bool := r.holds.startsWith "On every" ||
  r.holds.endsWith "where the integrand and the formula shown are both defined."
#guard let r := o "sin(log(x))"; r.verdict == "integral" && interval r && r.checked &&
  r.holds.startsWith "For x > 0, on every open interval"
-- (rule 14, the final claim: the route's theorem without "exactly as shown" (`stated`) where the shown text reads
-- back to another tree (written numbers) and ADR 0078's checker does not take it; was `checked`)
#guard let r := o "cos(log(3*x+6))"; (r.checked || r.claim.kind == .stated) && r.holds.startsWith "For x > −2, on every open interval"
#guard let r := o "arctan(x+1)"; (r.checked || r.claim.kind == .stated) && interval r          -- before §15: germ wording, checked numerically
#guard let r := o "log(x)*sin(x*log(x)) + sin(x*log(x))"; r.checked && r.holds.startsWith "For x > 0, on every open interval"
-- (b)'s reason: no interval from the route; since ADR 0078's final claim the formula is proved as printed by the one
-- checker (rule 14: was `!checked`)
#guard let r := o "exp(3*x)*arctan(exp(x))"; r.verdict == "integral" && !interval r && r.checked

/-! ## Why `segArgs` leaves log arguments out (ADR 0076 §15.6; the lead confirmed, 2026-12-23)

With the signed draft's `segArgs` (log arguments listed), `segOK_of_admQ` is false: `log(1/x)` is `AdmQ`, but its
argument `1/x` is undefined at `0`, inside `[0, 1]`. (`log x` is no counterexample: its argument `x` is defined
everywhere.) The built `segArgs` lists none for it, and `segOK_of_admQ` holds. -/

def segArgsDraft : DExpr → List DExpr
  | .add a b | .mul a b => segArgsDraft a ++ segArgsDraft b
  | .neg a | .inv a | .zpow a _ | .exp a => segArgsDraft a
  | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .arctan a => a :: segArgsDraft a
  | _ => []

example : AdmQ (.log (.inv X)) = true ∧
    ¬ (∀ a ∈ segArgsDraft (.log (.inv X)), ∀ t ∈ Set.uIcc ((0 : ℚ) : ℝ) 1, a.DefinedAt (fun _ => 0) t) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (.inv X) (by simp [segArgsDraft]) 0 (by simp [Set.uIcc])
  simp [X, DExpr.DefinedAt, DExpr.val] at this

example : SegOK 0 1 (.log (.inv X)) := segOK_of_admQ _ (by decide) 1

end Risch.Tool.TestAdr76Anchor
