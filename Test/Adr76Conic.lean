import Risch.Analytic.QI.ArcAffine
import Risch.Analytic.QI.SegCheck

/-! # ADR 0076 §18, step A: the general curve `y² = q` (witnesses, traps, and what each condition is for) -/

set_option autoImplicit false
namespace Risch.Analytic.Conic.TestAdr76Conic
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.ArcG0 Risch.Analytic.AC1 Risch.Analytic.Conic Risch.M2I Filter Topology

/-! ## Witnesses and traps -/

def wSqrt : ParamW := ⟨.zpow .x 2, .x, .param 0⟩                       -- y² = x
def d1 : DExpr := .inv (.add (.rat 1) (.neg (.zpow .x 2)))
def wPlus : ParamW := ⟨.mul (.mul (.rat 2) .x) d1, .mul (.add (.rat 1) (.zpow .x 2)) d1, .mul .x (.inv (.add (.rat 1) (.param 0)))⟩   -- y² = x² + 1
def wMinus : ParamW := ⟨.mul (.add (.rat 1) (.zpow .x 2)) d1, .mul (.mul (.rat 2) .x) d1, .mul (.param 0) (.inv (.add .x (.rat 1)))⟩  -- y² = x² − 1
def qPlus : DExpr := .add (.zpow .x 2) (.rat 1)
def qMinus : DExpr := .add (.zpow .x 2) (.rat (-1))
#guard checkConic .x wSqrt && checkConic qPlus wPlus && checkConic qMinus wMinus
-- a square `q` is no conic: `y² = 1` with `Y = 1`, and `y² = x²` with `Y = X`
#guard !checkConic (.rat 1) ⟨.x, .rat 1, .x⟩ && !checkConic (.zpow .x 2) ⟨.x, .x, .x⟩
#guard !checkConic qPlus wMinus && !checkConic qMinus wPlus && !checkConic .x wPlus
-- √(x²(x² + 1)) with r = x and r = −x: both pass, so only `ConicAt`'s sign separates them
#guard checkRoots qPlus ⟨[(.mul (.zpow .x 2) qPlus, .x)], [], []⟩ && checkRoots qPlus ⟨[(.mul (.zpow .x 2) qPlus, .neg .x)], [], []⟩
#guard !checkRoots qPlus ⟨[(.mul (.rat 2) qPlus, .rat 1)], [], []⟩ && !checkRoots qPlus ⟨[(qMinus, .rat 1)], [], []⟩
example : ¬ ConicAt qPlus wPlus ⟨[(.mul (.zpow .x 2) qPlus, .x)], [], []⟩ (-1) := fun h => by
  have := (h.2.2.2.2.2.1 (.mul (.zpow .x 2) qPlus, .x) (List.mem_cons_self ..)).2.2
  simp only [DExpr.val] at this; linarith
/-! ## `arcsin(1/x)` (the lead, 2026-12-24): the arctan argument is `2s/(1 + s²)/(1 + (1 − s²)/(1 + s²)) = s` -/

def den2 : DExpr := .inv (.mul (.rat 2) .x)
/-- `x > 1`: `s = x − √(x² − 1)` in `(0, 1)`. -/
def wR : ParamW := ⟨.mul (.add (.rat 1) (.zpow .x 2)) den2, .mul (.add (.rat 1) (.neg (.zpow .x 2))) den2, .add .x (.neg (.param 0))⟩
/-- `x < −1`: `s = x + √(x² − 1)` in `(−1, 0)`. -/
def wL : ParamW := ⟨.mul (.add (.rat 1) (.zpow .x 2)) den2, .mul (.add (.zpow .x 2) (.rat (-1))) den2, .add .x (.param 0)⟩
def ix : DExpr := .inv .x
def rR (red : List DExpr) : RootW := ⟨[(qMinus, .rat 1)], [(ix, ix)], red⟩
def rL (red : List DExpr) : RootW := ⟨[(qMinus, .rat 1)], [(ix, .neg ix)], red⟩
def sqM : DExpr := .rpow qMinus (1/2)
def acsc : DExpr := .arcsin ix
/-- `x·arcsin(1/x) + log(x + √(x² − 1))`, and its mirror image on `x < −1`. -/
def PR : DExpr := .add (.mul .x acsc) (.log (.add .x sqM))
def PL : DExpr := .add (.mul .x acsc) (.log (.neg (.add .x (.neg sqM))))
def PLwrong : DExpr := .add (.mul .x acsc) (.neg (.log (.neg (.add .x (.neg sqM)))))
def chk (c : ℚ) (w : ParamW) (rs : RootW) (e P : DExpr) : Bool :=
  [true, false].any fun b => match lowerQ ιI (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) b) with
    | some k => match buildK k with
      | .rep rc => checkQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) ⟨b, rc, c⟩ && segAll (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) b)
      | _ => false
    | none => false
def isNE (c : ℚ) (w : ParamW) (rs : RootW) (e : DExpr) : Bool :=
  AdmQAt c (gOfC w rs e) && segAll (gOfC w rs e) && match runQ PE ιI (fun _ => ⟨[], []⟩) (gOfC w rs e) with
   | .ran _ _ _ _ .notElementary => true | _ => false
#guard checkConic qMinus wR && checkConic qMinus wL && checkRoots qMinus (rR [.x]) && checkRoots qMinus (rL [.x])
-- unreduced: no anchor. Reduced: `c = 0` passes, on both sides
#guard !AdmQAt 0 (gOfC wR (rR []) acsc) && AdmQAt 0 (gOfC wR (rR [.x]) acsc) && AdmQAt 0 (gOfC wL (rL [.x]) acsc)
-- the printed formulas are accepted; wrong ones, and wrong reduced forms, are not
#guard chk 0 wR (rR [.x]) acsc PR && chk 0 wL (rL [.x]) acsc PL && !chk 0 wL (rL [.x]) acsc PLwrong
#guard !chk 0 wR (rR [.x]) acsc (.add (.mul .x acsc) (.neg (.log (.add .x sqM)))) && !chk 0 wR (rR []) acsc PR
-- (each wrong form is 0 at the anchor, so it would pass if it were written; `fwdC` is the unreduced one)
#guard [DExpr.neg .x, .mul (.rat 2) .x, .add .x (.zpow .x 2), .zpow .x 2].all fun t =>
  !AdmQAt 0 (gOfC wR (rR [t]) acsc) && !chk 0 wR (rR [t]) acsc PR && AdmQAt 0 (.arctan t)
def rawR : DExpr := .mul (uX ix wR) (.inv (.add (.rat 1) (rootS wR ix)))
#guard [DExpr.neg .x, .mul (.rat 2) .x, .add .x (.zpow .x 2), .zpow .x 2, .inv .x].all fun t => ((rR [t]).red.find? (sameV rawR ·)).isNone
#guard ((rR [.x]).red.find? (sameV rawR ·)).isSome
-- notElementary: arcsin(1/x)/x; control: arcsin(1/x)
#guard isNE 0 wR (rR [.x]) (.mul acsc ix) && isNE 0 wL (rL [.x]) (.mul acsc ix) && !isNE 0 wR (rR [.x]) acsc
-- arccos(1/x): its reduced argument is `(1 − s)/(1 + s)`, anchor `c = 1`, on both sides (for the unreduced argument with `wMinus` the review found none on `x < −1`)
def acsec : DExpr := .arccos ix
def tS : DExpr := .mul (.add (.rat 1) (.neg .x)) (.inv (.add (.rat 1) .x))
#guard AdmQAt 1 (gOfC wR (rR [tS]) acsec) && AdmQAt 1 (gOfC wL (rL [tS]) acsec) && !AdmQAt 1 (gOfC wL (rL [.x]) (.arcsin ix))
-- its divisor `1 + s` is 0 only at `s = −1`: `segCheck` on `(−1, 2)`, which holds `σ` and the anchor on both sides
#guard segCheck 1 (some (-1)) (some 2) (gOfC wR (rR [tS]) acsec) && segCheck 1 (some (-1)) (some 2) (gOfC wL (rL [tS]) acsec)
#guard !segCheck 1 (some (-2)) (some 2) (gOfC wL (rL [tS]) acsec)
/-- `chk` with `segCheck` on `(−1, 2)` for `segAll`: `s ↦ (1 − s)/(1 + s)` has a pole at −1. -/
def chkS (w : ParamW) (rs : RootW) (e P : DExpr) : Bool :=
  [true, false].any fun b => match lowerQ ιI (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) b) with
    | some k => match buildK k with
      | .rep rc => checkQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) ⟨b, rc, 1⟩ && segCheck 1 (some (-1)) (some 2) (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) b)
      | _ => false
    | none => false
def cosR : DExpr := .add (.mul .x acsec) (.neg (.log (.add .x sqM)))
def cosL : DExpr := .add (.mul .x acsec) (.neg (.log (.neg (.add .x (.neg sqM)))))
def cosWrong : DExpr := .add (.mul .x acsec) (.log (.neg (.add .x (.neg sqM))))
-- each side has its own witness and formula: neither formula passes on the other side
#guard chkS wR (rR [tS]) acsec cosR && chkS wL (rL [tS]) acsec cosL
#guard !chkS wL (rL [tS]) acsec cosWrong && !chkS wL (rL [tS]) acsec cosR && !chkS wR (rR [tS]) acsec cosL

-- the review's M1: `1/0` in `red` would pass every other check and leave no usable point (`zero_div_vacuous`)
#guard !checkRoots qMinus (rR [.x, .inv (.rat 0)]) && !checkRoots qMinus (rR [.inv (.add .x (.neg .x))]) && checkRoots qMinus (rL [tS])
theorem zero_div_vacuous (q : DExpr) (w : ParamW) (a b : List (DExpr × DExpr)) (x : ℝ) : ¬ ConicAt q w ⟨a, b, [.x, .inv (.rat 0)]⟩ x :=
  fun h => by simpa [DExpr.DefinedAt, DExpr.val] using h.2.2.2.2.2.2 (.inv (.rat 0)) (by simp)

/-- Every `x > 1` is usable. -/
theorem wR_usable {x : ℝ} (hx : 1 < x) : ConicAt qMinus wR (rR [.x]) x := by
  have hq : qMinus.DefinedAt e0 x := ⟨⟨trivial, .inl (by norm_num)⟩, trivial⟩
  have hv : qMinus.val e0 x = x ^ 2 - 1 := by simp [qMinus, DExpr.val]; ring
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hy := Real.sq_sqrt hp.le
  have hlt : Real.sqrt (x ^ 2 - 1) < x := by rw [Real.sqrt_lt' (by linarith)]; linarith
  have hs : sigC qMinus wR x = x - Real.sqrt (x ^ 2 - 1) := by simp only [sigC, wR, DExpr.val, envQ, hv, ite_true]; ring
  have hd : den2.DefinedAt e0 (sigC qMinus wR x) := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [DExpr.val]; rw [hs]; push_cast; have : 0 < x - Real.sqrt (x ^ 2 - 1) := by linarith
    positivity
  refine ⟨hq, by rw [hv]; exact hp, ⟨trivial, trivial⟩, ⟨⟨trivial, trivial, .inl (by norm_num)⟩, hd⟩,
    ⟨⟨trivial, trivial, .inl (by norm_num)⟩, hd⟩, ?_, ?_⟩
  · intro p hp
    simp only [rR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hq, trivial, by simp [DExpr.val]⟩
    · have : (0 : ℝ) < x := by linarith
      exact ⟨⟨trivial, this.ne'⟩, ⟨trivial, this.ne'⟩, by simpa [ix, DExpr.val] using this⟩
  · intro t ht; simp only [rR, List.mem_singleton] at ht; subst ht; trivial
#print axioms wR_usable

/-! ## `arccos(1/x)` on `x < −1` (the lead, 2026-12-24): the anchor 1 is no limit of `σ`, which stays in `(−1, 0)`; reachability is proved
from the argument `(1 − s)/(1 + s)`, defined on `(−1, 2)` -/

/-- For `x < −1`, `σ x = x + √(x² − 1)` is in `(−1, 0)`. -/
theorem wL_range {x : ℝ} (hx : x < -1) : -1 < sigC qMinus wL x ∧ sigC qMinus wL x < 0 := by
  have hv : qMinus.val e0 x = x ^ 2 - 1 := by simp [qMinus, DExpr.val]; ring
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hs : sigC qMinus wL x = x + Real.sqrt (x ^ 2 - 1) := by simp only [sigC, wL, DExpr.val, envQ, hv, ite_true]
  have hlt : Real.sqrt (x ^ 2 - 1) < -x := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hgt : -1 - x < Real.sqrt (x ^ 2 - 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  rw [hs]; constructor <;> linarith

/-- **`arccos(1/x)`, `x < −1`: the anchor 1 is reached.** -/
theorem arccos_left_segOK {x : ℝ} (hx : x < -1) : SegOK 1 (sigC qMinus wL x) (gOfC wL (rL [tS]) acsec) := by
  have h : segCheck 1 (some (-1)) (some 2) (gOfC wL (rL [tS]) acsec) = true := by decide +kernel
  obtain ⟨a, b⟩ := wL_range hx
  refine segCheck_sound h ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain rfl : -1 = c := by simpa using hc
    push_cast; exact a
  · obtain rfl : 2 = c := by simpa using hc
    push_cast; linarith

/-- Every `x < −1` is usable, with either reduced form. -/
theorem wL_usable {x : ℝ} (hx : x < -1) : ConicAt qMinus wL (rL [.x]) x ∧ ConicAt qMinus wL (rL [tS]) x := by
  have hq : qMinus.DefinedAt e0 x := ⟨⟨trivial, .inl (by norm_num)⟩, trivial⟩
  have hv : qMinus.val e0 x = x ^ 2 - 1 := by simp [qMinus, DExpr.val]; ring
  obtain ⟨h1, h2⟩ := wL_range hx
  have hd : den2.DefinedAt e0 (sigC qMinus wL x) := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [DExpr.val]; push_cast; exact mul_ne_zero two_ne_zero h2.ne
  have hp : ∀ p ∈ (rL [.x]).rad ++ (rL [.x]).arc, p.1.DefinedAt e0 x ∧ p.2.DefinedAt e0 x ∧ 0 < p.2.val e0 x := by
    intro p hp
    simp only [rL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h0 : x < 0 := by linarith
    rcases hp with rfl | rfl
    · exact ⟨hq, trivial, by simp [DExpr.val]⟩
    · exact ⟨⟨trivial, h0.ne⟩, ⟨trivial, h0.ne⟩, by simpa [ix, DExpr.val] using h0⟩
  have hX : wL.X.DefinedAt e0 (sigC qMinus wL x) := ⟨⟨trivial, trivial, .inl (by norm_num)⟩, hd⟩
  have hY : wL.Y.DefinedAt e0 (sigC qMinus wL x) := ⟨⟨⟨trivial, .inl (by norm_num)⟩, trivial⟩, hd⟩
  refine ⟨⟨hq, by rw [hv]; nlinarith, ⟨trivial, trivial⟩, hX, hY, hp, fun t ht => ?_⟩,
    ⟨hq, by rw [hv]; nlinarith, ⟨trivial, trivial⟩, hX, hY, hp, fun t ht => ?_⟩⟩
  · simp only [rL, List.mem_singleton] at ht; subst ht; trivial
  · simp only [rL, List.mem_singleton] at ht; subst ht
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
    simp only [DExpr.val]; push_cast; exact (by linarith : (0 : ℝ) < 1 + sigC qMinus wL x).ne'
#print axioms arccos_left_segOK
#print axioms wL_usable

end Risch.Analytic.Conic.TestAdr76Conic
