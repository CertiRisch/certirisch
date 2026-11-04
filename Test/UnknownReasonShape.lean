import Risch

/-!
# `UnknownReason.parametricLogDeriv`'s payload (v0.4 review M-1; P11's list form)

Since P11 (U1 (a), signed off) the payload is a nonempty list of questions `PLDQ T`, each an
exp-step index `j` with its `b` (`T.stepAt j hj = .exp b`), `α : Lvl j`, the site and the bound;
the run builds them with `askAt` (P2/P3). Sanity tests for `Tower.IsExpStepAt` (kept):
- it holds at an exp step, including **level 0** (`θ = eˣ` over `ℚ(x)`, which P0's shape could not
  cite), and at a lower exp step of a taller tower;
- **negative controls:** it fails at a log step, at an index past the top, and on the base tower.
-/

namespace Risch.Test.UnknownReasonShape

open Risch

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
/-- `ℚ(x)(eˣ)`. -/
def Texp : Tower 1 := T0.snoc (.exp x)
/-- `ℚ(x)(log x)`. -/
def Tlog : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
/-- `ℚ(x)(eˣ)(log x)`: the exp step is below the top. -/
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((map_ne_zero _).mpr (Lvl.x_ne_zero 0)))

theorem exp_at_0 : Texp.IsExpStepAt 0 := Or.inl ⟨rfl, x, rfl⟩
theorem exp_below_top : Tel.IsExpStepAt 0 := Or.inr exp_at_0

theorem not_log_step : ¬ Tlog.IsExpStepAt 0 := by
  rintro (⟨-, b, hb⟩ | h)
  · cases hb
  · exact h
theorem not_log_step_top : ¬ Tel.IsExpStepAt 1 := by
  rintro (⟨-, b, hb⟩ | (⟨h, -⟩ | h))
  · cases hb
  · cases h
  · exact h
theorem not_past_top : ¬ Texp.IsExpStepAt 1 := by
  rintro (⟨h, -⟩ | h)
  · cases h
  · exact h
theorem not_base (j : ℕ) : ¬ T0.IsExpStepAt j := id

/-- §10's control instance `(α, θ) = (−1/2, eˣ)` at level 0, as a cited question (degree bound). -/
def q0 : PLDQ Texp := askAt T0 x (-1 / 2 : Lvl 0) .degreeBound 0
def r0 : UnknownReason Texp := .parametricLogDeriv [q0] (List.cons_ne_nil _ _)
/-- Two questions. -/
def r0' : UnknownReason Texp :=
  .parametricLogDeriv [q0, askAt T0 x (-1 / 2 : Lvl 0) .specialDenom 3] (List.cons_ne_nil _ _)
#guard q0.j = 0 ∧ q0.bound = 0

end Risch.Test.UnknownReasonShape
