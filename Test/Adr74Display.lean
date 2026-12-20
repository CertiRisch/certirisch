import Risch.Display.Core

/-!
# ADR 0074: the display checker's tests (frozen draft)

Part 1 (trig): `∫ tan x = −log|cos x|`, `∫ cot x = log|sin x|`, `∫ sec x = log|sec x + tan x|`,
`∫ csc x = −log|csc x + cot x|` pass `checkT`; forgeries fail (a wrong constant; another integrand), and where a
forgery passes the check its conditions narrow the claim (a missing `abs` adds `cos x > 0`; a display whose only
vanishing denominator is the encoding's, `tan x · cos x` for `∫ cos x`, adds `cos x ≠ 0`, decision 2).
Part 2's tests (radicals, Chebyshev's integral) come with part 2. D-S4 on `tan`: the conditions hold on `(−π/2, π/2)`,
and the reading gives `AntiderivOn` there.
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

end Risch.Display.Tests

#print axioms Risch.Display.derivD_hasDerivAt
#print axioms Risch.Display.encT_sound
#print axioms Risch.Display.checkT_antiderivOn
#print axioms Risch.Display.Tests.tan_antiderivOn
