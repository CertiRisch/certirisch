import Risch.Printed.Semantics

/-!
# Literal folding in the reader (the lead, 2026-12-24)

The reader takes a quotient of two integer literals as that rational number, a negated literal as the negative literal,
and `a − c·u` with `c` a literal as `a + (−c)·u`, so that what the printer writes for a rational number reads back as
that number (`(1/2)` as `1/2`, not `1·2⁻¹`). Only literals are folded: never anything containing `x`, a parameter or a
function.

`litFold_sound`: the folded tree is defined at the same points as the unfolded one and has the same value there.
-/

namespace Risch.Tool.LitFold

open Risch.Printed

/-- One node: `a·b⁻¹` of literals (`b ≠ 0`) as `a/b`; `−c` of a literal as `−c`; `a + −(c·u)` with `c` a literal as
`a + (−c)·u`. -/
def litNode : DExpr → DExpr
  | .mul (.rat a) (.inv (.rat b)) => if b = 0 then .mul (.rat a) (.inv (.rat b)) else .rat (a / b)
  | .neg (.rat c) => .rat (-c)
  | .add a (.neg (.mul (.rat c) u)) => .add a (.mul (.rat (-c)) u)
  | e => e

/-- **The fold**, bottom up. -/
def litFold : DExpr → DExpr
  | .add a b => litNode (.add (litFold a) (litFold b))
  | .mul a b => litNode (.mul (litFold a) (litFold b))
  | .neg a => litNode (.neg (litFold a))
  | .inv a => .inv (litFold a)
  | .zpow a k => .zpow (litFold a) k
  | .rpow a q => .rpow (litFold a) q
  | .exp a => .exp (litFold a) | .log a => .log (litFold a) | .abs a => .abs (litFold a)
  | .sin a => .sin (litFold a) | .cos a => .cos (litFold a) | .tan a => .tan (litFold a)
  | .cot a => .cot (litFold a) | .sec a => .sec (litFold a) | .csc a => .csc (litFold a)
  | .sinh a => .sinh (litFold a) | .cosh a => .cosh (litFold a) | .tanh a => .tanh (litFold a)
  | .coth a => .coth (litFold a) | .sech a => .sech (litFold a) | .csch a => .csch (litFold a)
  | .arctan a => .arctan (litFold a) | .arcsin a => .arcsin (litFold a) | .arccos a => .arccos (litFold a)
  | .floor a => .floor (litFold a)
  | e => e

/-- Two trees that agree: defined at the same points, equal there. -/
def Agree (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) : Prop :=
  (a.DefinedAt env t ↔ b.DefinedAt env t) ∧ (b.DefinedAt env t → a.val env t = b.val env t)

theorem litNode_agree (env : ℕ → ℝ) (t : ℝ) (e : DExpr) : Agree env t (litNode e) e := by
  unfold litNode
  split
  · rename_i a b
    split
    · exact ⟨Iff.rfl, fun _ => rfl⟩
    · rename_i hb
      refine ⟨?_, fun _ => ?_⟩
      · simp [DExpr.DefinedAt, DExpr.val, hb]
      · simp [DExpr.val, div_eq_mul_inv]
  · exact ⟨by simp [DExpr.DefinedAt], fun _ => by simp [DExpr.val]⟩
  · refine ⟨by simp [DExpr.DefinedAt], fun _ => ?_⟩
    simp [DExpr.val]
  · exact ⟨Iff.rfl, fun _ => rfl⟩

/-- A unary node keeps agreement when its definedness asks only a condition on the argument's value. -/
theorem agree_unary {env : ℕ → ℝ} {t : ℝ} {a a' : DExpr} (h : Agree env t a' a) (P : ℝ → Prop) (g : ℝ → ℝ)
    (D : DExpr → Prop) (V : DExpr → ℝ) (hD : ∀ e, D e ↔ e.DefinedAt env t ∧ P (e.val env t))
    (hV : ∀ e, V e = g (e.val env t)) : (D a' ↔ D a) ∧ (D a → V a' = V a) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun hd => ?_⟩
  · rw [hD, hD]
    constructor
    · rintro ⟨d, p⟩; have d' := h1.mp d; exact ⟨d', h2 d' ▸ p⟩
    · rintro ⟨d, p⟩; exact ⟨h1.mpr d, (h2 d).symm ▸ p⟩
  · rw [hV, hV, h2 ((hD a).mp hd).1]

theorem litFold_sound (env : ℕ → ℝ) (t : ℝ) (e : DExpr) : Agree env t (litFold e) e := by
  induction e with
  | add a b iha ihb =>
    have hn := litNode_agree env t (.add (litFold a) (litFold b))
    refine ⟨hn.1.trans ?_, fun hd => ?_⟩
    · simp only [DExpr.DefinedAt]; exact and_congr iha.1 ihb.1
    · have hd' : (DExpr.add (litFold a) (litFold b)).DefinedAt env t := by
        simp only [DExpr.DefinedAt] at hd ⊢; exact ⟨iha.1.mpr hd.1, ihb.1.mpr hd.2⟩
      simp only [litFold]; rw [hn.2 hd']
      simp only [DExpr.DefinedAt] at hd; simp only [DExpr.val]; rw [iha.2 hd.1, ihb.2 hd.2]
  | mul a b iha ihb =>
    have hn := litNode_agree env t (.mul (litFold a) (litFold b))
    refine ⟨hn.1.trans ?_, fun hd => ?_⟩
    · simp only [DExpr.DefinedAt]; exact and_congr iha.1 ihb.1
    · have hd' : (DExpr.mul (litFold a) (litFold b)).DefinedAt env t := by
        simp only [DExpr.DefinedAt] at hd ⊢; exact ⟨iha.1.mpr hd.1, ihb.1.mpr hd.2⟩
      simp only [litFold]; rw [hn.2 hd']
      simp only [DExpr.DefinedAt] at hd; simp only [DExpr.val]; rw [iha.2 hd.1, ihb.2 hd.2]
  | neg a iha =>
    have hn := litNode_agree env t (.neg (litFold a))
    refine ⟨hn.1.trans ?_, fun hd => ?_⟩
    · simp only [DExpr.DefinedAt]; exact iha.1
    · have hd' : (DExpr.neg (litFold a)).DefinedAt env t := by
        simp only [DExpr.DefinedAt] at hd ⊢; exact iha.1.mpr hd
      simp only [litFold]; rw [hn.2 hd']
      simp only [DExpr.DefinedAt] at hd; simp only [DExpr.val]; rw [iha.2 hd]
  | inv a iha =>
    show Agree env t (DExpr.inv (litFold a)) (DExpr.inv a)
    exact agree_unary (D := fun e => (DExpr.inv e).DefinedAt env t) (V := fun e => (DExpr.inv e).val env t) iha (· ≠ 0) (·⁻¹)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | zpow a k iha =>
    show Agree env t (DExpr.zpow (litFold a) k) (DExpr.zpow a k)
    exact agree_unary (D := fun e => (DExpr.zpow e k).DefinedAt env t) (V := fun e => (DExpr.zpow e k).val env t) iha (fun v => 0 ≤ k ∨ v ≠ 0) (· ^ k)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | rpow a q iha =>
    show Agree env t (DExpr.rpow (litFold a) q) (DExpr.rpow a q)
    exact agree_unary (D := fun e => (DExpr.rpow e q).DefinedAt env t) (V := fun e => (DExpr.rpow e q).val env t) iha (0 < ·) (Real.rpow · q)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | exp a iha =>
    show Agree env t (DExpr.exp (litFold a)) (DExpr.exp a)
    exact agree_unary (D := fun e => (DExpr.exp e).DefinedAt env t) (V := fun e => (DExpr.exp e).val env t) iha (fun _ => True) Real.exp
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | log a iha =>
    show Agree env t (DExpr.log (litFold a)) (DExpr.log a)
    exact agree_unary (D := fun e => (DExpr.log e).DefinedAt env t) (V := fun e => (DExpr.log e).val env t) iha (0 < ·) Real.log
      (fun _ => Iff.rfl) (fun _ => rfl)
  | abs a iha =>
    show Agree env t (DExpr.abs (litFold a)) (DExpr.abs a)
    exact agree_unary (D := fun e => (DExpr.abs e).DefinedAt env t) (V := fun e => (DExpr.abs e).val env t) iha (fun _ => True) (|·|)
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | sin a iha =>
    show Agree env t (DExpr.sin (litFold a)) (DExpr.sin a)
    exact agree_unary (D := fun e => (DExpr.sin e).DefinedAt env t) (V := fun e => (DExpr.sin e).val env t) iha (fun _ => True) Real.sin
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | cos a iha =>
    show Agree env t (DExpr.cos (litFold a)) (DExpr.cos a)
    exact agree_unary (D := fun e => (DExpr.cos e).DefinedAt env t) (V := fun e => (DExpr.cos e).val env t) iha (fun _ => True) Real.cos
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | tan a iha =>
    show Agree env t (DExpr.tan (litFold a)) (DExpr.tan a)
    exact agree_unary (D := fun e => (DExpr.tan e).DefinedAt env t) (V := fun e => (DExpr.tan e).val env t) iha (fun v => Real.cos v ≠ 0) (fun v => Real.sin v / Real.cos v)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | cot a iha =>
    show Agree env t (DExpr.cot (litFold a)) (DExpr.cot a)
    exact agree_unary (D := fun e => (DExpr.cot e).DefinedAt env t) (V := fun e => (DExpr.cot e).val env t) iha (fun v => Real.sin v ≠ 0) (fun v => Real.cos v / Real.sin v)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | sec a iha =>
    show Agree env t (DExpr.sec (litFold a)) (DExpr.sec a)
    exact agree_unary (D := fun e => (DExpr.sec e).DefinedAt env t) (V := fun e => (DExpr.sec e).val env t) iha (fun v => Real.cos v ≠ 0) (fun v => (Real.cos v)⁻¹)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | csc a iha =>
    show Agree env t (DExpr.csc (litFold a)) (DExpr.csc a)
    exact agree_unary (D := fun e => (DExpr.csc e).DefinedAt env t) (V := fun e => (DExpr.csc e).val env t) iha (fun v => Real.sin v ≠ 0) (fun v => (Real.sin v)⁻¹)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | sinh a iha =>
    show Agree env t (DExpr.sinh (litFold a)) (DExpr.sinh a)
    exact agree_unary (D := fun e => (DExpr.sinh e).DefinedAt env t) (V := fun e => (DExpr.sinh e).val env t) iha (fun _ => True) Real.sinh
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | cosh a iha =>
    show Agree env t (DExpr.cosh (litFold a)) (DExpr.cosh a)
    exact agree_unary (D := fun e => (DExpr.cosh e).DefinedAt env t) (V := fun e => (DExpr.cosh e).val env t) iha (fun _ => True) Real.cosh
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | tanh a iha =>
    show Agree env t (DExpr.tanh (litFold a)) (DExpr.tanh a)
    exact agree_unary (D := fun e => (DExpr.tanh e).DefinedAt env t) (V := fun e => (DExpr.tanh e).val env t) iha (fun _ => True) Real.tanh
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | coth a iha =>
    show Agree env t (DExpr.coth (litFold a)) (DExpr.coth a)
    exact agree_unary (D := fun e => (DExpr.coth e).DefinedAt env t) (V := fun e => (DExpr.coth e).val env t) iha (· ≠ 0) (fun v => (Real.tanh v)⁻¹)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | sech a iha =>
    show Agree env t (DExpr.sech (litFold a)) (DExpr.sech a)
    exact agree_unary (D := fun e => (DExpr.sech e).DefinedAt env t) (V := fun e => (DExpr.sech e).val env t) iha (fun _ => True) (fun v => (Real.cosh v)⁻¹)
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | csch a iha =>
    show Agree env t (DExpr.csch (litFold a)) (DExpr.csch a)
    exact agree_unary (D := fun e => (DExpr.csch e).DefinedAt env t) (V := fun e => (DExpr.csch e).val env t) iha (· ≠ 0) (fun v => (Real.sinh v)⁻¹)
      (fun _ => Iff.rfl) (fun _ => rfl)
  | arctan a iha =>
    show Agree env t (DExpr.arctan (litFold a)) (DExpr.arctan a)
    exact agree_unary (D := fun e => (DExpr.arctan e).DefinedAt env t) (V := fun e => (DExpr.arctan e).val env t) iha (fun _ => True) Real.arctan
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | arcsin a iha =>
    show Agree env t (DExpr.arcsin (litFold a)) (DExpr.arcsin a)
    exact agree_unary (D := fun e => (DExpr.arcsin e).DefinedAt env t) (V := fun e => (DExpr.arcsin e).val env t) iha (fun v => |v| < 1) Real.arcsin
      (fun _ => Iff.rfl) (fun _ => rfl)
  | arccos a iha =>
    show Agree env t (DExpr.arccos (litFold a)) (DExpr.arccos a)
    exact agree_unary (D := fun e => (DExpr.arccos e).DefinedAt env t) (V := fun e => (DExpr.arccos e).val env t) iha (fun v => |v| < 1) Real.arccos
      (fun _ => Iff.rfl) (fun _ => rfl)
  | floor a iha =>
    show Agree env t (DExpr.floor (litFold a)) (DExpr.floor a)
    exact agree_unary (D := fun e => (DExpr.floor e).DefinedAt env t) (V := fun e => (DExpr.floor e).val env t) iha (fun _ => True) (fun v => (Int.floor v : ℝ))
      (fun _ => by simp [DExpr.DefinedAt]) (fun _ => rfl)
  | _ => exact ⟨Iff.rfl, fun _ => rfl⟩

end Risch.Tool.LitFold
