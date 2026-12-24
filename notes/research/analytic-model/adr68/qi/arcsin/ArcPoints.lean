import DraftArcsin
set_option autoImplicit false
/-! ## Tests: honest witnesses, forgeries, the transform, end to end -/
namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic.QI Risch.M2I
def x : DExpr := .x
def r (q : ℚ) : DExpr := .rat q
def sq (u : DExpr) : DExpr := .rpow (.add (r 1) (.neg (.zpow u 2))) (1/2)
def d1 : DExpr := .inv (.add (r 1) (.zpow x 2))
def Xh : DExpr := .mul (.mul (r 2) x) d1
def Yh : DExpr := .mul (.add (r 1) (.neg (.zpow x 2))) d1
/-- the circle, u = x -/
def W1 : ParamW := ⟨Xh, Yh, .mul x (.inv (.add (r 1) (.param 0)))⟩
/-- u = 2x − 1 -/
def ua : DExpr := .add (.mul (r 2) x) (r (-1))
def W2 : ParamW := ⟨.mul (.add (r 1) Xh) (r (1/2)), Yh, .mul ua (.inv (.add (r 1) (.param 0)))⟩
#guard checkParam x W1 && checkParam ua W2
def wPole' : ParamW :=
  let dT : DExpr := .inv (.add (.add (.mul (r 5) (.zpow x 2)) (.mul (r 4) x)) (r 1))
  ⟨.mul (.add (.mul (r 4) (.zpow x 2)) (.mul (r 2) x)) dT, .mul (.add (.add (.mul (r 3) (.zpow x 2)) (.mul (r 4) x)) (r 1)) dT,
   .mul x (.inv (.add (.add (r 1) (.param 0)) (.neg (.mul (r 2) x))))⟩
#guard checkParam x wPole'
theorem pole_not_usable : ¬ ParamAt x wPole' (4/5) := by
  have hq : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  intro h; refine h.2.2.1.2.2 ?_
  simp only [DExpr.val, envY, ite_true, x, r, hq]; norm_num
theorem circle_usable {t : ℝ} (ht : |t| < 1) : ParamAt x W1 t := by
  refine ⟨trivial, ht, ⟨trivial, ⟨trivial, trivial⟩, ?_⟩, ?_, ?_⟩
  · simp only [DExpr.val, envY, ite_true, r]; push_cast; positivity
  · refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, .inl (by norm_num)⟩, ?_⟩
    simp only [DExpr.val, r, x]; push_cast
    have := sq_nonneg (sig x W1 t); exact (by positivity : (0:ℝ) < 1 + sig x W1 t ^ 2).ne'
  · refine ⟨⟨trivial, trivial, .inl (by norm_num)⟩, ⟨trivial, trivial, .inl (by norm_num)⟩, ?_⟩
    simp only [DExpr.val, r, x]; push_cast
    exact (by positivity : (0:ℝ) < 1 + sig x W1 t ^ 2).ne'
end Risch.Analytic.ArcG0
