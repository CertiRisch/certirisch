
/-! ## Tests: the worked instance (every hypothesis met), forged witnesses, the fragment -/
namespace Risch.Analytic.ArcG0
open Risch.Printed
def X : DExpr := .x
def Y0 : DExpr := .param 0
-- the worked instance: u = x, X(s) = 2s/(1 + s²), Y(s) = (1 − s²)/(1 + s²), S(x, y) = x/(1 + y)
def one : DExpr := .rat 1
def s2 : DExpr := .zpow X 2
def wHalf : ParamW := ⟨.mul (.mul (.rat 2) X) (.inv (.add one s2)), .mul (.add one (.neg s2)) (.inv (.add one s2)),
  .mul X (.inv (.add one Y0))⟩
#guard checkParam X wHalf
#guard checkCurve X wHalf && checkLeft wHalf && checkRight X wHalf
-- u = 2x − 1: X(s) = (1 + 2s/(1 + s²))/2 … the affine change composed with the circle (S(x, y) = (2x − 1)/(1 + y))
def u2 : DExpr := .add (.mul (.rat 2) X) (.rat (-1))
def wAff : ParamW := ⟨.mul (.add one (.mul (.mul (.rat 2) X) (.inv (.add one s2)))) (.rat (1/2)),
  .mul (.add one (.neg s2)) (.inv (.add one s2)), .mul u2 (.inv (.add one Y0))⟩
#guard checkParam u2 wAff
-- each check isolated by a forgery that passes the others
-- forged: Y's sign flipped: check 1 passes (Y² unchanged), check 2 fails
def wNeg : ParamW := ⟨wHalf.X, .neg wHalf.Y, wHalf.S⟩
#guard checkCurve X wNeg && !checkLeft wNeg && !checkParam X wNeg
-- check 1 alone: the circle's witness for the wrong argument u = 2x (checks 2 and 3 do not read u's curve
-- identity; check 1 does)
#guard !checkCurve (.mul (.rat 2) X) wHalf && checkLeft wHalf
-- check 3 alone. On an irreducible curve, checks 1 and 2 imply check 3 (a left inverse of a dominant map is
-- two-sided). Check 3 bites when y² = 1 − u² splits: u = 2x/(1 + x²) has 1 − u² = ((1 − x²)/(1 + x²))², two
-- components y = ±(1 − x²)/(1 + x²). A witness on one of them passes checks 1 and 2, and check 3 refuses it (the
-- printed y = √(1 − u²) is |(1 − x²)/(1 + x²)|, which changes component at |x| = 1).
def uSq : DExpr := .mul (.mul (.rat 2) X) (.inv (.add one s2))
def wOne : ParamW := ⟨X, .mul (.add one (.neg s2)) (.inv (.add one s2)), X⟩
#guard checkCurve uSq wOne && checkLeft wOne && !checkRight uSq wOne
-- forged: S off by a factor
def wS2 : ParamW := ⟨wHalf.X, wHalf.Y, .mul (.rat 2) wHalf.S⟩
#guard !checkParam X wS2
-- forged: X not on the curve for this u (u = 2x)
#guard !checkParam (.mul (.rat 2) X) wHalf
-- the fragment: one arcsin argument, rational; refused: two arguments, a non-rational argument, none
#guard (InArcG0 (.mul X (.arcsin X))).isSome
#guard (InArcG0 (.mul (.exp X) (.arcsin X))).isSome            -- exp of x elsewhere: allowed
#guard (InArcG0 (.add (.arcsin X) (.arcsin (.mul (.rat 2) X)))).isNone
#guard (InArcG0 (.arcsin (.exp X))).isNone
#guard (InArcG0 (.sin X)).isNone
end Risch.Analytic.ArcG0
