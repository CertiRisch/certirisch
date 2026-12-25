import Tool.CurvePoint

/-! ADR 0074 §17: `branchAt`, a real branch through a checked rational point, and its negative controls. -/

namespace Risch.Test.CurvePoint
open Risch Risch.Printed Risch.Display Risch.Display.Curve Risch.Display.Atoms

def X : Lvl 0 := LvlK.x 0
/-- The Bring button: `y⁵ + y = x`. -/
def bring : CurveQ := ⟨[-X, 1, 0, 0, 0, 1]⟩
/-- Its answer `(5/6)·x·y − (1/3)·y²`. -/
def bringD : DExpr := .add (.mul (.mul (.rat (5/6)) .x) .y) (.neg (.mul (.rat (1/3)) (.zpow .y 2)))
def sq : CurveQ := ⟨[-X, 0, 1]⟩                     -- y² = x
def one : CurveQ := ⟨[-1, 0, 1]⟩                    -- y² = 1

#guard branchAt bring 0 0 bringD .y
#guard branchAt bring 2 1 bringD .y
#guard branchAt sq 4 2 (.log .y) (.inv .y) && branchAt sq 4 (-2) .x (.inv .y)

-- off the curve; on the curve where `∂F/∂y = 0`; a curve with a double component
#guard !branchAt bring 0 1 bringD .y
#guard !branchAt bring (1/10^30) 0 bringD .y
#guard !branchAt sq 0 0 .x .y
#guard !branchAt ⟨[1, -2, 1]⟩ 0 1 .x .y              -- (y − 1)² = 0
-- no curve at all: `F = 0`, `F = 1`, no coefficients
#guard !branchAt ⟨[0, 0]⟩ 0 0 .x .y && !branchAt ⟨[1]⟩ 0 0 .x .y && !branchAt ⟨[]⟩ 0 0 .x .y
-- a coefficient undefined at the point (`y/x = 0` at `x = 0`)
#guard !branchAt ⟨[0, X⁻¹]⟩ 0 0 .x .y && branchAt ⟨[0, X⁻¹]⟩ 1 0 .x .y
-- a condition of the formula or of the integrand fails at the point
#guard !branchAt bring 0 0 bringD (.inv .y) && !branchAt bring 0 0 (.log .y) .y
#guard !branchAt sq 4 (-2) (.log .y) .y && !branchAt sq 4 2 (.log (.add .y (.rat (-2)))) .y
#guard !branchAt one 5 1 .x (.inv (.add .y (.rat (-1)))) && branchAt one 5 (-1) .x (.inv (.add .y (.rat (-1))))
#guard !branchAt bring 0 0 bringD (.floor .y) && branchAt sq (9/4) (3/2) .x (.floor .y)
-- a parameter
#guard !branchAt bring 0 0 (.param 0) .y

/-- The forgeries refused above are false: on `y² = x` no real branch passes through `(0, 0)` on an open interval. -/
example : ¬ ∃ p q : ℝ, p < 0 ∧ 0 < q ∧ ∃ yb : ℝ → ℝ, IsBranch sq (Set.Ioo p q) yb ∧ yb 0 = 0 := by
  rintro ⟨p, q, hp, hq, yb, hb, h0⟩
  have e : sq.evy ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) = 0 := by
    simp only [CurveQ.evy, valQ_eq]
    exact_mod_cast (by decide +kernel :
      (∑ i : Fin sq.F.length, (i : ℚ) * valQ (sq.F.get i) 0 * (0 : ℚ) ^ ((i : ℕ) - 1)) = 0)
  exact (hb.2.2.1 0 ⟨hp, hq⟩).2 (by simpa [h0] using e)

/-- The theorem at the button's point. -/
example : ∃ p q : ℝ, p < (0 : ℚ) ∧ (0 : ℚ) < q ∧ ∃ yb : ℝ → ℝ, IsBranch bring (Set.Ioo p q) yb ∧ yb (0 : ℚ) = (0 : ℚ) :=
  have h : branchAt bring 0 0 bringD .y = true := by decide +kernel
  let ⟨p, q, hp, hq, yb, hb, h0, _⟩ := branchAt_sound h
  ⟨p, q, hp, hq, yb, hb, h0⟩

/-- info: 'Risch.Display.Curve.branchAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms branchAt_sound
/-- info: 'Risch.Tool.Proved.byC_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Risch.Tool.Proved.byC_branch

end Risch.Test.CurvePoint
