import Risch.Analytic.QI.AnchorDefs

/-!
# ADR 0076 §17: the interval check (`segCheck`)

The statements at an anchor (§15) and Q3b-S ask `SegOK c s e`: every trigonometric and arctan argument of `e` is defined
on the segment from the anchor `c` to `s`. The tool names an interval (`for x > −2`); this file proves the link. The
code that finds the interval is untrusted: an interval is printed only when `segCheck` accepts it, and
`segCheck_sound` then gives `SegOK c s e` at **every** point `s` of it. The check is by syntax: each `inv`, negative
power and `log` inside a listed argument must have a linear argument `p·x + q`, of constant sign on the interval
(read at its ends). Anything else is refused.
-/

set_option autoImplicit false

namespace Risch.Analytic.QI

open Risch Risch.Printed

/-- `e = p·x + q` by syntax. -/
def linD : DExpr → Option (ℚ × ℚ)
  | .x => some (1, 0)
  | .rat r => some (0, r)
  | .add a b => match linD a, linD b with
    | some l, some m => some (l.1 + m.1, l.2 + m.2) | _, _ => none
  | .neg a => match linD a with | some l => some (-l.1, -l.2) | none => none
  | .mul a b => match linD a, linD b with
    | some l, some m => if l.1 = 0 then some (l.2 * m.1, l.2 * m.2)
        else if m.1 = 0 then some (l.1 * m.2, l.2 * m.2) else none
    | _, _ => none
  | .inv a => match linD a with | some l => if l.1 = 0 then some (0, l.2⁻¹) else none | none => none
  | .y => none          -- the curve variable: not a function of `x` alone
  | .arccos _ => none
  | _ => none

/-- The open interval; `none` is ±∞. -/
def InIv (lo hi : Option ℚ) (t : ℝ) : Prop := (∀ a ∈ lo, (a : ℝ) < t) ∧ ∀ b ∈ hi, t < (b : ℝ)

/-- `p·t + q > 0` on the whole open interval. -/
def posOn (lo hi : Option ℚ) (l : ℚ × ℚ) : Bool :=
  if l.1 = 0 then decide (0 < l.2)
  else if 0 < l.1 then (match lo with | some a => decide (0 ≤ l.1 * a + l.2) | none => false)
  else (match hi with | some b => decide (0 ≤ l.1 * b + l.2) | none => false)

def nzOn (lo hi : Option ℚ) (l : ℚ × ℚ) : Bool := posOn lo hi l || posOn lo hi (-l.1, -l.2)

/-- `e` is defined on the whole open interval. -/
def defOn (lo hi : Option ℚ) : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => defOn lo hi a && defOn lo hi b
  | .neg a | .exp a | .sin a | .cos a | .arctan a => defOn lo hi a
  | .inv a => defOn lo hi a && (match linD a with | some l => nzOn lo hi l | none => false)
  | .zpow a k => defOn lo hi a && (decide (0 ≤ k) || (match linD a with | some l => nzOn lo hi l | none => false))
  | .log a => defOn lo hi a && (match linD a with | some l => posOn lo hi l | none => false)
  | .y => false         -- the curve variable: `DefinedAt` is `False` on it
  | .arccos _ => false  -- needs `|a| < 1` on the interval, which this check does not test
  | _ => false

/-- The check: `e` is in the ℚ(i) fragment (`segArgs` lists nothing for a function outside it, so without this a bare
`arccos x` or `y` would pass unread), the anchor is inside, and every listed argument is defined on the interval. -/
def segCheck (c : ℚ) (lo hi : Option ℚ) (e : DExpr) : Bool :=
  InQI e &&
  (match lo with | some a => decide (a < c) | none => true) &&
  (match hi with | some b => decide (c < b) | none => true) && (segArgs e).all (defOn lo hi)

theorem linD_val (t : ℝ) : ∀ (e : DExpr) (l : ℚ × ℚ), linD e = some l →
    e.val (fun _ => 0) t = (l.1 : ℝ) * t + l.2 := by
  intro e
  induction e with
  | x => intro l h; simp only [linD, Option.some.injEq] at h; subst h; simp [DExpr.val]
  | rat r => intro l h; simp only [linD, Option.some.injEq] at h; subst h; simp [DExpr.val]
  | add a b iha ihb =>
    intro l h; simp only [linD] at h
    split at h <;> simp at h
    rename_i l1 l2 h1 h2; subst h
    simp only [DExpr.val, iha _ h1, ihb _ h2]; push_cast; ring
  | neg a ih =>
    intro l h; simp only [linD] at h
    split at h <;> simp at h
    rename_i l1 h1; subst h
    simp only [DExpr.val, ih _ h1]; push_cast; ring
  | mul a b iha ihb =>
    intro l h; simp only [linD] at h
    split at h
    · rename_i l1 l2 h1 h2
      split_ifs at h with h3 h4 <;> simp only [Option.some.injEq] at h <;> subst h <;>
        simp only [DExpr.val, iha _ h1, ihb _ h2]
      · rw [h3]; push_cast; ring
      · rw [h4]; push_cast; ring
    · simp at h
  | inv a ih =>
    intro l h; simp only [linD] at h
    split at h
    · rename_i l1 h1
      split_ifs at h with h3
      simp only [Option.some.injEq] at h; subst h
      simp only [DExpr.val, ih _ h1]; rw [h3]; push_cast; simp
    · simp at h
  | _ => intro l h; simp [linD] at h

theorem posOn_sound {lo hi : Option ℚ} {l : ℚ × ℚ} (h : posOn lo hi l = true) {t : ℝ} (ht : InIv lo hi t) :
    0 < (l.1 : ℝ) * t + l.2 := by
  unfold posOn at h
  split_ifs at h with h0 h1
  · have : 0 < l.2 := by simpa using h
    rw [h0]; simpa using this
  · split at h
    · rename_i a
      have h2 : (0 : ℝ) ≤ l.1 * a + l.2 := by exact_mod_cast (by simpa using h : 0 ≤ l.1 * a + l.2)
      have h3 : (0 : ℝ) < l.1 := by exact_mod_cast h1
      nlinarith [ht.1 a rfl]
    · simp at h
  · split at h
    · rename_i b
      have h2 : (0 : ℝ) ≤ l.1 * b + l.2 := by exact_mod_cast (by simpa using h : 0 ≤ l.1 * b + l.2)
      have h3 : (l.1 : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp h1) h0
      nlinarith [ht.2 b rfl]
    · simp at h

theorem nzOn_sound {lo hi : Option ℚ} {l : ℚ × ℚ} (h : nzOn lo hi l = true) {t : ℝ} (ht : InIv lo hi t) :
    (l.1 : ℝ) * t + l.2 ≠ 0 := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact (posOn_sound h ht).ne'
  · have := posOn_sound h ht
    push_cast at this; intro h0; linarith

theorem defOn_sound {lo hi : Option ℚ} {t : ℝ} (ht : InIv lo hi t) :
    ∀ e : DExpr, defOn lo hi e = true → e.DefinedAt (fun _ => 0) t := by
  intro e
  induction e with
  | x | rat _ => intro _; trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [defOn, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | arctan a ih => intro h; exact ih h
  | inv a ih =>
    intro h; simp only [defOn, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i l hl; exact ⟨ih h1, by rw [linD_val t a l hl]; exact nzOn_sound h2 ht⟩
    · simp at h2
  | zpow a k ih =>
    intro h; simp only [defOn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨ih h1, h2.imp id fun h2 => ?_⟩
    split at h2
    · rename_i l hl; rw [linD_val t a l hl]; exact nzOn_sound h2 ht
    · simp at h2
  | log a ih =>
    intro h; simp only [defOn, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i l hl; exact ⟨ih h1, by rw [linD_val t a l hl]; exact posOn_sound h2 ht⟩
    · simp at h2
  | _ => intro h; simp [defOn] at h

/-- **Soundness:** an accepted interval satisfies `SegOK` at every one of its points. -/
theorem segCheck_sound {c : ℚ} {lo hi : Option ℚ} {e : DExpr} (h : segCheck c lo hi e = true) {s : ℝ}
    (hs : InIv lo hi s) : SegOK c s e := by
  simp only [segCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  intro a ha t ht
  refine defOn_sound ?_ a (h3 a ha)
  rw [Set.mem_uIcc] at ht
  constructor
  · rintro x rfl
    have hc : (x : ℝ) < c := by exact_mod_cast (by simpa using h1 : x < c)
    have hx := hs.1 x rfl
    rcases ht with ht | ht <;> linarith [ht.1]
  · rintro x rfl
    have hc : (c : ℝ) < x := by exact_mod_cast (by simpa using h2 : c < x)
    have hx := hs.2 x rfl
    rcases ht with ht | ht <;> linarith [ht.2]

end Risch.Analytic.QI
