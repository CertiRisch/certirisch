import Risch.Analytic.QI.ArcAffine

/-!
# ADR 0076 §16: tests of the arcsin/arccos checks

Honest witnesses, forgeries (each refused by the check it fails), the pole at `x = 4/5` (the first statement's
counterexample: the checker accepts the witness, and `ParamAt` excludes the point), printed formulas with their wrong
signs, half-integer powers.
-/

set_option autoImplicit false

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
/-- The printed formula, checked at anchor `c` (the witness from the builder, either order). -/
def pr (c : ℚ) (u : DExpr) (w : ParamW) (e P : DExpr) : Bool :=
  [true, false].any fun b => match lowerQ ιI (diffQ ⟨fwd u w P, []⟩ (gOf u w e) b) with
    | some k => match buildK k with | .rep rc => checkQ ⟨fwd u w P, []⟩ (gOf u w e) ⟨b, rc, c⟩ | _ => false
    | none => false
def as : DExpr := .arcsin x
def ac : DExpr := .arccos x
def W1c : ParamW := ⟨Yh, Xh, .mul (.param 0) (.inv (.add (r 1) x))⟩   -- the rotated circle: `T(s) = s` for arccos
#guard checkParam x W1c
def om : DExpr := .add (r 1) (.neg (.mul x x))
def Pas : DExpr := .add (.mul x as) (sq x)
def Pac : DExpr := .add (.mul x ac) (.neg (sq x))
#guard pr 0 x W1 as Pas                                                   -- ∫ arcsin x
#guard !pr 0 x W1 as (.add (.mul x as) (.neg (sq x)))                     -- the wrong sign
#guard pr 0 x W1c ac Pac && pr 1 x W1 ac Pac                              -- ∫ arccos x, two ways
#guard !pr 0 x W1 ac Pac                                                  -- anchor 0, first circle: arctan 1 is not rational
#guard !pr 0 x W1c ac (.add (.mul x ac) (sq x))
#guard pr 0 x W1 (.mul as (.inv (sq x))) (.mul (r (1/2)) (.zpow as 2))    -- ∫ arcsin x/√(1 − x²)
#guard pr 0 ua W2 (.arcsin ua) (.add (.mul (.mul (r (1/2)) ua) (.arcsin ua)) (.mul (r (1/2)) (sq ua)))
-- the exponent k of (1 − u²)^(k/2) matters
#guard pr 0 x W1 (.mul as (.rpow om (-1/2))) (.mul (r (1/2)) (.zpow as 2))
#guard pr 0 x W1 (.mul (.mul (r (-3)) x) (.rpow om (1/2))) (.rpow om (3/2))
-- forged witnesses, each refused by the check it fails
def wNeg : ParamW := ⟨Xh, .neg Yh, W1.S⟩
def uSq : DExpr := Xh
def wOne : ParamW := ⟨x, Yh, x⟩
#guard checkCurve x wNeg && !checkLeft wNeg && !checkParam x wNeg
#guard checkCurve uSq wOne && checkLeft wOne && !checkRight uSq wOne && !checkParam uSq wOne
#guard !checkCurve (.mul (r 2) x) W1 && checkLeft W1
-- the transform
#guard InQI (fwd x W1 (.rpow om (-3/2)))
#guard !InQI (fwd x W1 (.rpow om (1/3)))
#guard !InQI (fwd x W1 (.rpow (.add (r 2) (.neg (.mul x x))) (1/2)))
#guard InQI (fwd x W1 (.add as ac)) && !InQI (fwd x W1 (.arcsin (.mul (r 2) x)))
#guard !Plain (.sinh x) && !Plain .y && Plain (.mul (.exp x) as)
-- the pole witness (AS-S1's counterexample, permanent): accepted by the checker, not usable at 4/5 (`pole_not_usable`)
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

/-! ## `u = αx + β`: the whole interval (`ArcAffine.lean`) -/
#guard checkParam (uAff 1 0) (wAff 1 0 false) && checkParam (uAff 1 0) (wAff 1 0 true)
#guard checkParam (uAff 2 (-1)) (wAff 2 (-1) false) && checkParam (uAff (-1/3) (2/5)) (wAff (-1/3) (2/5) true)
#guard !checkParam (uAff 0 (1/2)) (wAff 0 (1/2) false)                    -- u constant: refused
#guard !checkParam (uAff 1 0) (wAff 2 0 false)                            -- another u's witness
#guard segAll (gOf (uAff 2 (-1)) (wAff 2 (-1) false) (.mul (.arcsin (uAff 2 (-1))) (.sin x)))
-- sin(1/x) has a pole inside the interval: refused; 1/x outside every trigonometric argument is no obstacle
#guard !segAll (gOf (uAff 1 0) (wAff 1 0 false) (.mul as (.sin (.inv x))))
#guard segAll (gOf (uAff 1 0) (wAff 1 0 true) (.mul ac (.inv x)))
-- `definedEverywhere` is not vacuous: a divisor with a real root, a log and a root are refused
#guard definedEverywhere (.inv (.add (r 1) (.zpow x 2))) && [.inv x, .inv (.add (.zpow x 2) (r (-2))), .log x].all fun d => !definedEverywhere d
end Risch.Analytic.ArcG0
