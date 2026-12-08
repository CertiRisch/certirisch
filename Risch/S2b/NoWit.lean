import Risch.S2b.PtDyn
import Risch.BuildK.Walk

/-!
# ADR 0051 S2b-P2: on the headline's scope the builder pushes no witness generator

The builder pushes a witness generator only at a log step it splits, and it splits only after an
exp step found a fractional coefficient on a log generator. On `S2bInR` an exp argument has no
`x`-dependent exp or log in it (its `sfShape` is `P`, `S` or `C`, and it mentions no log), so its
value is a level-`0` element plus a constant, as is every exp generator's argument; a span
relation `D v = Σ rⱼ wⱼ` then puts `Σ_{log j} rⱼ tⱼ` in level `0` plus constants, which forces
`rⱼ = 0` (the generators are transcendental).

This file: the structural part of the shapes (`noXEL_of_shape`).
-/

namespace Risch.S2b

open Risch Risch.TB Risch.M2I

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- No `x`-dependent exp or log occurs (structurally). -/
def noXEL : ExprK K → Bool
  | .x | .cst _ => true
  | .add a b | .mul a b => noXEL a && noXEL b
  | .neg a | .inv a | .zpow a _ => noXEL a
  | e@(.exp _) | e@(.log _) => xFreeE e

/-- A log occurs (structurally). -/
def hasLogS : ExprK K → Bool
  | .x | .cst _ => false
  | .add a b | .mul a b => hasLogS a || hasLogS b
  | .neg a | .inv a | .zpow a _ | .exp a => hasLogS a
  | .log _ => true

/-- A structural log is a log subterm. -/
theorem exists_log_of_hasLogS : ∀ a : ExprK K, hasLogS a = true →
    ∃ t ∈ a.subterms, ∃ c, t = .log c
  | .x, h | .cst _, h => by simp [hasLogS] at h
  | .add b c, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
      exact ⟨_, ExprK.mem_subterms_add.2 (.inr (.inl ht)), d, rfl⟩
    · obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS c h
      exact ⟨_, ExprK.mem_subterms_add.2 (.inr (.inr ht)), d, rfl⟩
  | .mul b c, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
      exact ⟨_, ExprK.mem_subterms_mul.2 (.inr (.inl ht)), d, rfl⟩
    · obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS c h
      exact ⟨_, ExprK.mem_subterms_mul.2 (.inr (.inr ht)), d, rfl⟩
  | .neg b, h => by
    obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
    exact ⟨_, (ExprK.mem_subterms_unary (f := ExprK.neg) rfl).2 (.inr ht), d, rfl⟩
  | .inv b, h => by
    obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
    exact ⟨_, (ExprK.mem_subterms_unary (f := ExprK.inv) rfl).2 (.inr ht), d, rfl⟩
  | .zpow b z, h => by
    obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
    exact ⟨_, (ExprK.mem_subterms_unary (f := fun a => ExprK.zpow a z) rfl).2 (.inr ht), d, rfl⟩
  | .exp b, h => by
    obtain ⟨t, ht, d, rfl⟩ := exists_log_of_hasLogS b h
    exact ⟨_, (ExprK.mem_subterms_unary (f := ExprK.exp) rfl).2 (.inr ht), d, rfl⟩
  | .log b, _ => ⟨_, (ExprK.mem_subterms_unary (f := ExprK.log) rfl).2 (.inl rfl), b, rfl⟩

/-- An `x`-free expression has no `x`-dependent exp or log. -/
theorem noXEL_of_xFree : ∀ a : ExprK K, xFreeE a = true → noXEL a = true
  | .x, h => by simp [xFreeE] at h
  | .cst _, _ => rfl
  | .add b c, h | .mul b c, h => by
    simp only [xFreeE, Bool.and_eq_true] at h
    simp [noXEL, noXEL_of_xFree b h.1, noXEL_of_xFree c h.2]
  | .neg b, h | .inv b, h | .zpow b _, h => by
    simp only [xFreeE] at h; simp [noXEL, noXEL_of_xFree b h]
  | .exp b, h | .log b, h => by simpa [noXEL] using h

/-- **The shapes.** An expression of `sfShape` class `P`, `S` or `C` that mentions no log has no
`x`-dependent exp or log. -/
theorem noXEL_of_shape : ∀ a : ExprK K,
    ((sfShape a).1 = .P ∨ (sfShape a).1 = .S ∨ (sfShape a).1 = .C) → hasLogS a = false →
    noXEL a = true
  | .x, _, _ | .cst _, _, _ => rfl
  | .add b c, hs, hl => by
    by_cases hx : xFreeE (ExprK.add b c) = true
    · exact noXEL_of_xFree _ hx
    have hl' : hasLogS b = false ∧ hasLogS c = false := by simpa [hasLogS] using hl
    simp only [sfShape, hx, Bool.false_eq_true, ite_false] at hs
    have key : ((sfShape b).1 = .P ∨ (sfShape b).1 = .S ∨ (sfShape b).1 = .C) ∧
        ((sfShape c).1 = .P ∨ (sfShape c).1 = .S ∨ (sfShape c).1 = .C) := by
      revert hs
      cases (sfShape b).1 <;> cases (sfShape c).1 <;> simp
    simp [noXEL, noXEL_of_shape b key.1 hl'.1, noXEL_of_shape c key.2 hl'.2]
  | .mul b c, hs, hl => by
    by_cases hx : xFreeE (ExprK.mul b c) = true
    · exact noXEL_of_xFree _ hx
    have hl' : hasLogS b = false ∧ hasLogS c = false := by simpa [hasLogS] using hl
    simp only [sfShape, hx, Bool.false_eq_true, ite_false] at hs
    have key : ((sfShape b).1 = .P ∨ (sfShape b).1 = .S ∨ (sfShape b).1 = .C) ∧
        ((sfShape c).1 = .P ∨ (sfShape c).1 = .S ∨ (sfShape c).1 = .C) := by
      revert hs
      cases (sfShape b).1 <;> cases (sfShape c).1 <;> simp
    simp [noXEL, noXEL_of_shape b key.1 hl'.1, noXEL_of_shape c key.2 hl'.2]
  | .neg b, hs, hl => by
    by_cases hx : xFreeE (ExprK.neg b) = true
    · exact noXEL_of_xFree _ hx
    simp only [sfShape, hx, Bool.false_eq_true, ite_false] at hs
    simp [noXEL, noXEL_of_shape b hs (by simpa [hasLogS] using hl)]
  | .inv b, hs, hl => by
    by_cases hx : xFreeE (ExprK.inv b) = true
    · exact noXEL_of_xFree _ hx
    simp only [sfShape, hx, Bool.false_eq_true, ite_false] at hs
    have hb : (sfShape b).1 = .P ∨ (sfShape b).1 = .S ∨ (sfShape b).1 = .C := by
      revert hs; cases (sfShape b).1 <;> simp
    simp [noXEL, noXEL_of_shape b hb (by simpa [hasLogS] using hl)]
  | .zpow b z, hs, hl => by
    by_cases hx : xFreeE (ExprK.zpow b z) = true
    · exact noXEL_of_xFree _ hx
    simp only [sfShape, hx, Bool.false_eq_true, ite_false] at hs
    have hb : (sfShape b).1 = .P ∨ (sfShape b).1 = .S ∨ (sfShape b).1 = .C := by
      revert hs; cases (sfShape b).1 <;> simp
    simp [noXEL, noXEL_of_shape b hb (by simpa [hasLogS] using hl)]
  | .exp b, hs, _ => by
    by_cases hx : xFreeE (ExprK.exp b) = true
    · simpa [noXEL] using hx
    simp [sfShape, hx] at hs
  | .log _, _, hl => by simp [hasLogS] at hl

end Risch.S2b
