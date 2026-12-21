import Risch.Display.Radical

/-!
# ADR 0074: the display checker's tests (frozen draft)

Part 1 (trig): `∫ tan x = −log|cos x|`, `∫ cot x = log|sin x|`, `∫ sec x = log|sec x + tan x|`,
`∫ csc x = −log|csc x + cot x|` pass `checkT`; forgeries fail (a wrong constant; another integrand), and where a
forgery passes the check its conditions narrow the claim (a missing `abs` adds `cos x > 0`; a display whose only
vanishing denominator is the encoding's, `tan x · cos x` for `∫ cos x`, adds `cos x ≠ 0`, decision 2).
D-S4 on `tan`: the conditions hold on `(−π/2, π/2)`, and the reading gives `AntiderivOn` there.
Part 2 (radicals): Chebyshev's integral passes `checkR` with its witnesses (compiled `#guard`s; a kernel proof of
that check exceeds the budget, normalizing degree-8 rational functions), forgeries fail; D-S4 on `∫ x/√(x²+1)`:
no condition fails on `ℝ`, and the reading gives `AntiderivOn` on all of `ℝ`.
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

/-! ## D-S4: non-vacuity (`tan` on `(−π/2, π/2)`) -/

open Real in
theorem tan_conds : ∀ t ∈ Set.Ioo (-(π / 2)) (π / 2),
    CondsAt (fun _ => 0) t (defCond (.neg (.log (.abs (.cos x))))) ∧ CondsAt (fun _ => 0) t (defCond (.tan x)) := by
  intro t ht
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [defCond, x, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · show 0 < |Real.cos t|; simp [DExpr.val, x]; exact hc.ne'
    · show Real.cos t ≠ 0; simp [DExpr.val, x]; exact hc.ne'
  · intro c hc'
    simp only [defCond, x, List.mem_cons, List.not_mem_nil, or_false] at hc'
    subst hc'; show Real.cos t ≠ 0; simp [DExpr.val, x]; exact hc.ne'

/-- **The reading, on `tan`:** `−log|cos x|` is an antiderivative of `tan x` on `(−π/2, π/2)`. -/
theorem tan_antiderivOn :
    (form (.neg (.log (.abs (.cos x))))).AntiderivOn (fun _ => 0) (fun t => (DExpr.tan x).val (fun _ => 0) t)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  checkT_antiderivOn _ (by decide +kernel) tan_conds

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

-- a degenerate witness (zero) is refused, not taken as an inverse
#guard !checkR (form cheb) chebF [[0, 0], [0, 0]]
-- no radical at all: refused (part 1's trig answers are not radical answers)
#guard !checkR (form (.neg (.log (.abs (.cos x))))) (.tan x) []

/-! ## D-S4 (part 2): `∫ x/√(x²+1) = √(x²+1)` on `ℝ` -/

def q2 : DExpr := .add (.zpow x 2) (.rat 1)
def sq : DExpr := .rpow q2 (1 / 2)
def sqF : DExpr := .mul x (.rpow q2 (-1 / 2))

#guard radOf (derivD sq) == some ((encQ q2).getD 0, 2)
#guard checkR (form sq) sqF []
-- forgeries: the wrong power, the wrong constant
#guard !checkR (form sq) (.rpow q2 (-1 / 2)) []
#guard !checkR (form (.mul (.rat 2) sq)) sqF []

theorem sq_conds : ∀ t ∈ (Set.univ : Set ℝ), CondsAt (fun _ => 0) t (defCond (form sq).main) ∧
    CondsAt (fun _ => 0) t (defCond sqF) ∧ CondsAt (fun _ => 0) t (witConds []) := by
  intro t _
  have h : 0 < q2.val (fun _ => 0) t := by simp only [q2, x, DExpr.val]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp [form, sq, q2, x, defCond] at hc
    subst hc; exact h
  · intro c hc
    simp [sqF, q2, x, defCond] at hc
    subst hc; exact h
  · intro c hc; simp [witConds] at hc

/-- **The reading, on a radical:** `√(x²+1)` is an antiderivative of `x/√(x²+1)` on `ℝ`. -/
theorem sq_antiderivOn :
    (form sq).AntiderivOn (fun _ => 0) (fun t => sqF.val (fun _ => 0) t) Set.univ :=
  checkR_antiderivOn _ (by decide +kernel) sq_conds

end Risch.Display.Tests

#print axioms Risch.Display.derivD_hasDerivAt
#print axioms Risch.Display.encT_sound
#print axioms Risch.Display.checkT_antiderivOn
#print axioms Risch.Display.Tests.tan_antiderivOn
#print axioms Risch.Display.encR_sound
#print axioms Risch.Display.checkR_antiderivOn
#print axioms Risch.Display.Tests.sq_antiderivOn
