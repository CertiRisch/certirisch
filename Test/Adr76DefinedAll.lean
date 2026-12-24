import Risch.Analytic.QI.ArcAffine
open Risch Risch.Printed Risch.Display Risch.Analytic.QI Risch.Analytic.ArcG0

/-! # ADR 0076 §16.5: `definedEverywhere` accepts everything the two checks it replaces did

`defAllOld`, `segAllOld` (ArcAffine, signed 2026-12-23) and `trivialOld` (the tool's, ADR 0070 §28.31) are copies of the
definitions removed. -/

namespace Risch.TestAdr76DefinedAll

def defAllOld : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => defAllOld a && defAllOld b
  | .neg a | .exp a | .sin a | .cos a | .arctan a => defAllOld a
  | .inv a => defAllOld a && nz a
  | .zpow a k => defAllOld a && (decide (0 ≤ k) || nz a)
  | _ => false
def segAllOld (e : DExpr) : Bool := InQI e && (segArgs e).all defAllOld
def trivialOld : Cond → Bool
  | .ne0 (.rat q) => q != 0
  | .pos (.rat q) => 0 < q
  | _ => false

theorem plain_of_old : ∀ a, defAllOld a = true → Plain a = true := by
  intro a
  induction a with
  | x | rat _ => intro _; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [defAllOld, Bool.and_eq_true] at h; simp [Plain, iha h.1, ihb h.2]
  | neg a ih | exp a ih | sin a ih | cos a ih | arctan a ih => exact ih
  | inv a ih | zpow a _ ih => intro h; simp only [defAllOld, Bool.and_eq_true] at h; exact ih h.1
  | _ => intro h; simp [defAllOld] at h

/-- `nz`'s numerator is nonzero, so a constant it accepts is nonzero. -/
theorem cond_of_nz {a : DExpr} (hp : Plain a = true) (h : nz a = true) : condEverywhere (.ne0 a) = true := by
  by_cases hq : ∃ q, a = .rat q
  · obtain ⟨q, rfl⟩ := hq
    have := nz_ne h (t := 0) trivial
    simpa [condEverywhere, DExpr.val] using this
  · have : condEverywhere (.ne0 a) = (Plain a && nz a) := by
      cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hq
    rw [this, hp, h]; rfl

/-- **The new check accepts everything `defAll` did.** -/
theorem new_of_defAll : ∀ a, defAllOld a = true → definedEverywhere a = true := by
  intro a
  induction a with
  | x | rat _ => intro _; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [defAllOld, Bool.and_eq_true] at h
    simpa [definedEverywhere, defCond, List.all_append] using And.intro (iha h.1) (ihb h.2)
  | neg a ih | exp a ih | sin a ih | cos a ih | arctan a ih => exact ih
  | inv a ih =>
    intro h; simp only [defAllOld, Bool.and_eq_true] at h
    simp only [definedEverywhere, defCond, List.all_cons, Bool.and_eq_true]
    exact ⟨cond_of_nz (plain_of_old a h.1) h.2, ih h.1⟩
  | zpow a k ih =>
    intro h; simp only [defAllOld, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [definedEverywhere, defCond, List.all_append, Bool.and_eq_true]
    refine ⟨?_, ih h.1⟩
    by_cases hk : k < 0
    · simp only [hk, ite_true, List.all_cons, List.all_nil, Bool.and_true]
      exact cond_of_nz (plain_of_old a h.1) (h.2.resolve_left (by omega))
    · simp [hk]
  | _ => intro h; simp [defAllOld] at h

/-- **The new `segAll` accepts everything the old one did.** -/
theorem segAll_of_old {e : DExpr} (h : segAllOld e = true) : segAll e = true := by
  simp only [segAllOld, segAll, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun a ha => new_of_defAll a (h.2 a ha)⟩

/-- **The new check accepts everything the tool's old one did.** -/
theorem new_of_trivial {d : DExpr} (h : (defCond d).all trivialOld = true) : definedEverywhere d = true := by
  rw [List.all_eq_true] at h
  refine List.all_eq_true.2 fun c hc => ?_
  have := h c hc
  cases c with
  | ne0 a | pos a => cases a <;> first | exact this | simp [trivialOld] at this
  | _ => simp [trivialOld] at this

/-! ## What is new, and what stays refused -/
def r (q : ℚ) : DExpr := .rat q
def q1 : DExpr := .add (r 1) (.zpow .x 2)
-- new for `segAll`: the logarithm of a positive constant inside an argument; `defAllOld` refuses every logarithm
#guard segAll (.sin (.mul (.log (r 2)) .x)) && !segAllOld (.sin (.mul (.log (r 2)) .x))
-- new for the tool: a divisor k·(1 + x²)ʲ, `trivialOld` refuses it
#guard definedEverywhere (.inv q1) && !(defCond (.inv q1)).all trivialOld
#guard definedEverywhere (.zpow q1 (-3)) && definedEverywhere (.mul (.sin .x) (.inv (.mul (r (-2)) q1)))
-- refused: zero, a real root, a logarithm of x, a pole of tan, the curve variable
#guard [.inv (r 0), .inv .x, .inv (.add (.zpow .x 2) (r (-2))), .log .x, .log (r 0), .log (r (-1)), .tan .x, .y, .floor .x,
  .arcsin .x, .rpow q1 (1 / 2)].all fun d : DExpr => !definedEverywhere d
-- forgery: a parameter. `nz` alone reads it as 0 and accepts 1/(1 + a), which is undefined at a = −1
#guard nz (.add (r 1) (.param 0)) && !definedEverywhere (.inv (.add (r 1) (.param 0)))
#guard !definedEverywhere (.inv (.add q1 (.param 0))) && definedEverywhere (.mul (.param 0) (.inv q1))
-- forgery: 1/(1/x). Its divisor 1/x has numerator 1, so that condition passes alone, but 1/x is 0 at 0 in Lean: the
-- formula is refused by its inner divisor x (so one condition alone proves nothing: the induction needs them all)
#guard condEverywhere (.ne0 (.inv .x)) && !definedEverywhere (.inv (.inv .x))
-- true but still refused: 2 + cos(x), x² + 4, x⁴ + 1 (the rule covers k·(1 + x²)ʲ only)
#guard [.inv (.add (r 2) (.cos .x)), .inv (.add (r 4) (.zpow .x 2)), .inv (.add (r 1) (.zpow .x 4))].all fun d : DExpr => !definedEverywhere d

end Risch.TestAdr76DefinedAll
