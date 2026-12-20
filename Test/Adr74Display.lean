import Risch.Display.Radical

/-!
# ADR 0074: the display checker's tests (frozen draft)

Part 1 (trig): `∫ tan x = −log|cos x|`, `∫ cot x = log|sin x|`, `∫ sec x = log|sec x + tan x|`,
`∫ csc x = −log|csc x + cot x|` pass `checkT`; forgeries fail (a wrong constant; another integrand), and where a
forgery passes the check its conditions narrow the claim (a missing `abs` adds `cos x > 0`; a display whose only
vanishing denominator is the encoding's, `tan x · cos x` for `∫ cos x`, adds `cos x ≠ 0`, decision 2).
Part 2 (radicals): Chebyshev's `∫ x/√(x⁴ + 10x² − 96x − 71) = (1/8)·log|A + B·√p|` passes `checkR` with the witnesses
`(A − B·y)/N` (`N = A² − B²·p`) and `y/p`; a forged witness and the wrong sign of `y` fail.
-/

namespace Risch.Display.Tests

open Risch Risch.Printed Risch.Display

def Cond.tag : Cond → String
  | .ne0 _ => "ne0" | .pos _ => "pos" | .cosNe0 _ => "cosNe0" | .sinNe0 _ => "sinNe0" | .absLt1 _ => "absLt1"
  | .nonInt _ => "nonInt" | .rootOK _ _ => "rootOK" | .denNe0 _ => "denNe0"
def tags (a : DExpr) : List String := (defCond a).map Cond.tag
def form (m : DExpr) : DForm := ⟨m, []⟩

/-! ## Part 1: trig -/

open DExpr in
def x : DExpr := .x

-- the four targets
#guard checkT (form (.neg (.log (.abs (.cos x))))) (.tan x)
#guard checkT (form (.log (.abs (.sin x)))) (.cot x)
#guard checkT (form (.log (.abs (.add (.sec x) (.tan x))))) (.sec x)
#guard checkT (form (.neg (.log (.abs (.add (.csc x) (.cot x)))))) (.csc x)
-- a multiple: ∫ tan(2x) = −(1/2)·log|cos 2x|
#guard checkT (form (.mul (.rat (-1/2)) (.log (.abs (.cos (.mul (.rat 2) x)))))) (.tan (.mul (.rat 2) x))
-- forgeries refused: a wrong constant, the wrong integrand, a sign
#guard !checkT (form (.mul (.rat 2) (.neg (.log (.abs (.cos x)))))) (.tan x)
#guard !checkT (form (.neg (.log (.abs (.cos x))))) (.cot x)
#guard !checkT (form (.log (.abs (.cos x)))) (.tan x)
-- the wrong multiple: −log|cos x| is not an antiderivative of tan(2x)
#guard !checkT (form (.neg (.log (.abs (.cos x))))) (.tan (.mul (.rat 2) x))
-- a root sum is not checked here
example (r : RootSum) : checkT ⟨.neg (.log (.abs (.cos x))), [r]⟩ (.tan x) = false := by simp [checkT]
-- a missing abs: the check passes, but the claim needs cos x > 0 (the log's argument), so no claim where cos x < 0
#guard checkT (form (.neg (.log (.cos x)))) (.tan x)
#guard tags (.neg (.log (.cos x))) = ["pos"]
#guard tags (.neg (.log (.abs (.cos x)))) = ["pos", "ne0"]
-- decision 2: `tan x · cos x` for `∫ cos x`: the only vanishing denominator is the encoding's (tan's cos); the check
-- passes and the claim needs cos x ≠ 0
#guard checkT (form (.mul (.tan x) (.cos x))) (.cos x)
#guard tags (.mul (.tan x) (.cos x)) = ["cosNe0"]
-- outside the encoding: x outside a trig function, π (floor terms keep `trig_floor_checked`)
#guard !checkT (form (.mul x (.sin x))) (.add (.sin x) (.mul x (.cos x)))
#guard !checkT (form (.add (.sin x) (.mul .pi (.floor x)))) (.cos x)

/-! ## Part 2: Chebyshev's integral -/

/-- `Σ cᵢ·xⁱ` (coefficients lowest first). -/
def poly (cs : List ℚ) : DExpr :=
  ((List.range cs.length).map fun i => DExpr.mul (.rat (cs.getD i 0)) (.zpow x i)).foldl .add (.rat 0)
def P : DExpr := poly [-71, -96, 10, 0, 1]
def y : DExpr := .rpow P (1 / 2)
def A : DExpr := poly [10001, 0, 3124, -1408, 54, -128, 20, 0, 1]
def B : DExpr := poly [781, -528, 27, -80, 15, 0, 1]
def cheb : DExpr := .mul (.rat (1 / 8)) (.log (.abs (.add A (.mul B y))))
def chebF : DExpr := .mul x (.inv y)

def pQ : Lvl 0 := (encQ P).getD 0
def aQ : Lvl 0 := (encQ A).getD 0
def bQ : Lvl 0 := (encQ B).getD 0
def nQ : Lvl 0 := aQ ^ 2 - bQ ^ 2 * pQ
/-- The witnesses (untrusted, computed here): `(A + B·y)⁻¹ = (A − B·y)/N`, `y⁻¹ = y/p`. -/
def wit : List RElt := [[aQ * nQ⁻¹, -bQ * nQ⁻¹], [0, pQ⁻¹]]

-- the unit's norm `N = A² − B²·p` is a constant (so `witConds` asks nothing)
#eval ((show Frac ℚ from nQ).1.num.natDegree, (show Frac ℚ from nQ).1.den.natDegree, (show Frac ℚ from nQ).1.num.coeff 0)
#guard radOf (derivD cheb) == some (pQ, 2)
#guard checkR (form cheb) chebF wit
-- forged witness (sign), the wrong sign of y, no witnesses
#guard !checkR (form cheb) chebF [[aQ * nQ⁻¹, bQ * nQ⁻¹], [0, pQ⁻¹]]
#guard !checkR (form (.mul (.rat (1 / 8)) (.log (.abs (.add A (.neg (.mul B y))))))) chebF wit
#guard !checkR (form cheb) chebF []
-- the witness check is what picks the inverse: a wrong candidate before the right ones is skipped
#guard checkR (form cheb) chebF ([[1, 1]] ++ wit)
-- the witnesses' denominators are conditions (decision 2): one per coefficient
#guard (witConds wit).length = 4
-- the claim needs p > 0 (the radical's base) and A + B·y ≠ 0
#guard (tags cheb).contains "pos" && (tags cheb).contains "ne0"

end Risch.Display.Tests
