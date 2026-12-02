import Risch.S2b.ExecPins
import Risch.ParamFront.Run

/-!
# ADR 0051 (S2b), stage S2b-E1: limited integration on non-log towers, generic in the oracle

`liNonLogOrcK`: today's limited integration of the drivers (`(drvs orc T).li`, a cited question read
as `fail`, as `RunParamsE.ofQ`'s `LI` reads it) over `TowerK K₀`, through the generic drivers `drvsK`
(families 1–2, with `paramExpXK` and `paramPrimXK` taking `ops`). It is generic in:
- the oracle family `orc` (`combFamK` is B1 over `K₀`, stage S2b-E1b);
- the constant readers (instance families and `ops`);
- the log-tower limited integration `liLog`.

`liNonLogK` (B-D8a), which fixes these to the `K₀` instance's choices, and its pin B-S5d are S2b-E1b
(the lead, 2026-12-01). Here: the pin at `ℚ` for **any** oracle family (`liNonLogOrcK_ofQ`): with
today's readers and `limitedIntegrateX` it is today's.
-/

namespace Risch.S2b

open Risch Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.S2

/-- **Limited integration on a tower over `K₀`, generic in the oracle** (S2b-E1): the drivers'
`li`, a cited question read as `fail`. The log test is the parametric front end's `logTowerB`. -/
def liNonLogOrcK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
    [FastResultant K₀] [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
    (ops0 : ExpOps K₀ K₀) (ops : ∀ n, ExpOps K₀ (LvlK K₀ n))
    (liLog : ∀ {n : ℕ}, TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
    (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) :
    LIAnswer (LvlK K₀ n) :=
  match (drvsK ops0 ops (fun T => Risch.PF.logTowerB T) liLog orc T).li lc w with
  | some (a, []) => a
  | _ => .fail

/-- At `ℚ`, the parametric front end's log test is today's. -/
theorem logTowerB_eq_isLogB : ∀ {n : ℕ} (T : Tower n), Risch.PF.logTowerB T = T.isLogB
  | 0, .base => rfl
  | _, .snoc T (.log _ _) => by
    show Risch.PF.logTowerB T = T.isLogB
    exact logTowerB_eq_isLogB T
  | _, .snoc _ (.exp _) => rfl

/-- **(proved) The pin at `ℚ`, for any oracle family:** with today's readers (`ExpOps.ofQ`, today's
instances) and today's log-tower limited integration, `liNonLogOrcK` is today's drivers' `li`, read
as `RunParamsE.ofQ`'s `LI` reads it. -/
theorem liNonLogOrcK_ofQ (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (lc w : Lvl n) :
    liNonLogOrcK (ExpOps.ofQ ℚ) (fun n => ExpOps.ofQ (Lvl n)) (fun T => limitedIntegrateX T) orc T
        lc w =
      match (drvs orc T).li lc w with
      | some (a, []) => a
      | _ => .fail := by
  unfold liNonLogOrcK
  have hlog : (fun {n : ℕ} (T : Tower n) => Risch.PF.logTowerB T) =
      (fun {n : ℕ} (T : Tower n) => Tower.isLogB T) := by
    funext n T; exact logTowerB_eq_isLogB T
  rw [hlog, drvsK_ofQ]
  rcases (drvs orc T).li lc w with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> rfl

end Risch.S2b
