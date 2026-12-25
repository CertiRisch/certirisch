import Risch.Display.Loose

/-!
# Negative integer powers as reciprocals (the lead, 2026-12-25)

The "Read as" line writes a negative power of a trigonometric function as a reciprocal (`tan(x)^-1` as `1/tan(x)`),
and the signed `looseSame` does not equate the two. `negPow` rewrites every `u^(−k)` (`k` a positive integer) to
`1/u^k` (`1/u` for `k = 1`) everywhere in a tree; it is applied to both sides before `looseSame`, which is unchanged.
`negPow_agree`: the rewritten tree is defined exactly where the original is, and has the same value there.
-/

namespace Risch.Display.Atoms

open Risch.Printed

/-- Every `u^(−k)`, `k ≥ 1`, as `1/u^k` (`1/u` when `k = 1`), everywhere in the tree. -/
def negPow : DExpr → DExpr
  | .zpow a k => if k = -1 then .inv (negPow a) else if k < 0 then .inv (.zpow (negPow a) (-k)) else .zpow (negPow a) k
  | .add a b => .add (negPow a) (negPow b)
  | .mul a b => .mul (negPow a) (negPow b)
  | .neg a => .neg (negPow a) | .inv a => .inv (negPow a) | .exp a => .exp (negPow a)
  | .rpow a q => .rpow (negPow a) q
  | .log a => .log (negPow a) | .abs a => .abs (negPow a) | .sin a => .sin (negPow a) | .cos a => .cos (negPow a)
  | .tan a => .tan (negPow a) | .cot a => .cot (negPow a) | .sec a => .sec (negPow a) | .csc a => .csc (negPow a)
  | .sinh a => .sinh (negPow a) | .cosh a => .cosh (negPow a) | .tanh a => .tanh (negPow a)
  | .coth a => .coth (negPow a) | .sech a => .sech (negPow a) | .csch a => .csch (negPow a)
  | .arctan a => .arctan (negPow a) | .arcsin a => .arcsin (negPow a) | .arccos a => .arccos (negPow a)
  | .floor a => .floor (negPow a)
  | e => e

/-- **Signed 2026-12-25 (the lead).** For every tree, parameter values and real `x`: the rewritten tree is defined at `x`
if and only if the original is, and then has the same value. -/
theorem negPow_agree (e : DExpr) (env : ℕ → ℝ) (t : ℝ) :
    ((negPow e).DefinedAt env t ↔ e.DefinedAt env t) ∧
      (e.DefinedAt env t → (negPow e).val env t = e.val env t) := by
  induction e with
  | zpow a k ih =>
    by_cases h1 : k = -1
    · subst h1
      simp only [negPow, ite_true, DExpr.DefinedAt, DExpr.val]
      refine ⟨⟨fun h => ⟨ih.1.1 h.1, Or.inr (by rw [← ih.2 (ih.1.1 h.1)]; exact h.2)⟩, fun h => ?_⟩, fun h => ?_⟩
      · have hv : a.val env t ≠ 0 := h.2.resolve_left (by omega)
        exact ⟨ih.1.2 h.1, by rw [ih.2 h.1]; exact hv⟩
      · rw [ih.2 h.1, zpow_neg_one]
    · by_cases h2 : k < 0
      · simp only [negPow, h1, h2, ite_false, ite_true, DExpr.DefinedAt, DExpr.val]
        have hk : 0 < -k := by omega
        refine ⟨⟨fun h => ⟨ih.1.1 h.1.1, Or.inr ?_⟩, fun h => ?_⟩, fun h => ?_⟩
        · intro h0; apply h.2; rw [ih.2 (ih.1.1 h.1.1), h0, zero_zpow _ (by omega)]
        · have hv : a.val env t ≠ 0 := h.2.resolve_left (by omega)
          refine ⟨⟨ih.1.2 h.1, Or.inl hk.le⟩, ?_⟩
          rw [ih.2 h.1]; exact zpow_ne_zero _ hv
        · rw [ih.2 h.1, ← zpow_neg, neg_neg]
      · simp only [negPow, h1, h2, ite_false, DExpr.DefinedAt, DExpr.val]
        refine ⟨⟨fun h => ⟨ih.1.1 h.1, Or.inl (by omega)⟩, fun h => ⟨ih.1.2 h.1, Or.inl (by omega)⟩⟩, fun h => ?_⟩
        rw [ih.2 h.1]
  | add a b iha ihb | mul a b iha ihb =>
    refine ⟨?_, fun h => ?_⟩
    · simp only [negPow, DExpr.DefinedAt]; exact and_congr iha.1 ihb.1
    · simp only [negPow, DExpr.val]; rw [iha.2 h.1, ihb.2 h.2]
  | x | param | rat | pi | algRoot | y => exact ⟨Iff.rfl, fun _ => rfl⟩
  | _ a =>
    rename_i ih
    refine ⟨?_, fun h => ?_⟩
    · simp only [negPow, DExpr.DefinedAt]
      first
        | exact ih.1
        | exact ⟨fun h => ⟨ih.1.1 h.1, by rw [← ih.2 (ih.1.1 h.1)]; exact h.2⟩,
            fun h => ⟨ih.1.2 h.1, by rw [ih.2 h.1]; exact h.2⟩⟩
    · simp only [negPow, DExpr.val]
      rw [ih.2 (by first | exact h | exact h.1)]

/-- `looseSame` after `negPow` on both sides. -/
def looseSameNeg (a b : DExpr) : Bool := looseSame (negPow a) (negPow b)

theorem looseSameNeg_sound {a b : DExpr} (h : looseSameNeg a b = true) (env : ℕ → ℝ) (t : ℝ) :
    (a.DefinedAt env t ↔ b.DefinedAt env t) ∧ (a.DefinedAt env t → a.val env t = b.val env t) := by
  have ha := negPow_agree a env t
  have hb := negPow_agree b env t
  have hl := looseSame_sound h env t
  refine ⟨ha.1.symm.trans (hl.1.trans hb.1), fun hd => ?_⟩
  rw [← ha.2 hd, hl.2 (ha.1.2 hd), hb.2 (hb.1.1 (hl.1.1 (ha.1.2 hd)))]

end Risch.Display.Atoms
