import Risch.Trig.Transfer

/-!
# Trig descent: expressions read in the scaled structure (ADR 0022, stage S3 helpers)

`S.scale w` (T8) has the same `A`, `P`, `E`, `Lg` read through `Scaled.of`, so an expression's
value and definedness in `Scaled L w` at `of t` are those in `L` at `t` (for `Expr`), and at
`of X` with constants through `of ∘ σ` (for `ExprK`).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]

omit [Differential L] in
lemma scaled_of_eq (w a : L) : (Scaled.of a : Scaled L w) = (Scaled.ringEquiv w).symm a := rfl

omit [Differential L] in
lemma scaled_of_eq_zero {w a : L} : (Scaled.of a : Scaled L w) = 0 ↔ a = 0 :=
  ⟨fun h => congrArg Scaled.val h, fun h => by rw [h]; rfl⟩

/-- An `Expr` read in `S.scale w` at `of t` is its reading in `S` at `t`. -/
theorem expr_eval_scale (S : ExpLog L) (w t : L) : ∀ e : Expr,
    e.eval (S.scale w) (Scaled.of t) = Scaled.of (e.eval S t) ∧
    (e.Defined (S.scale w) (Scaled.of t) ↔ e.Defined S t)
  | .x => ⟨rfl, Iff.rfl⟩
  | .rat q => ⟨by simp only [Expr.eval, scaled_of_eq, map_ratCast], Iff.rfl⟩
  | .add a b => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    obtain ⟨hb, hb'⟩ := expr_eval_scale S w t b
    exact ⟨by simp only [Expr.eval, ha, hb]; simp only [scaled_of_eq, map_add], by
      simp only [Expr.Defined, ha', hb']⟩
  | .mul a b => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    obtain ⟨hb, hb'⟩ := expr_eval_scale S w t b
    exact ⟨by simp only [Expr.eval, ha, hb]; simp only [scaled_of_eq, map_mul], by
      simp only [Expr.Defined, ha', hb']⟩
  | .neg a => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    exact ⟨by simp only [Expr.eval, ha]; simp only [scaled_of_eq, map_neg], by simp only [Expr.Defined, ha']⟩
  | .inv a => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    refine ⟨by simp only [Expr.eval, ha]; simp only [scaled_of_eq, map_inv₀], ?_⟩
    simp only [Expr.Defined, ha', ha, ne_eq, scaled_of_eq_zero]
  | .zpow a k => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    refine ⟨by simp only [Expr.eval, ha]; simp only [scaled_of_eq, map_zpow₀], ?_⟩
    simp only [Expr.Defined, ha', ha, ne_eq, scaled_of_eq_zero]
  | .exp a => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    refine ⟨by simp only [Expr.eval, ha]; rfl, ?_⟩
    simp only [Expr.Defined, ha', ha]
    exact Iff.rfl
  | .log a => by
    obtain ⟨ha, ha'⟩ := expr_eval_scale S w t a
    refine ⟨by simp only [Expr.eval, ha]; rfl, ?_⟩
    simp only [Expr.Defined, ha', ha]
    exact Iff.rfl

/-- `σ` read in `Scaled L w`. -/
def scaleHom {K : Type} [Field K] (σ : K →+* L) (w : L) : K →+* Scaled L w :=
  (Scaled.ringEquiv w).symm.toRingHom.comp σ

omit [Differential L] in
@[simp] lemma scaleHom_apply {K : Type} [Field K] (σ : K →+* L) (w : L) (c : K) :
    scaleHom σ w c = Scaled.of (σ c) := rfl

/-- An `ExprK` read in `S.scale w` at `of X`, constants by `of ∘ σ`, is its reading in `S`. -/
theorem exprK_eval_scale {K : Type} [Field K] [DecidableEq K] (σ : K →+* L) (S : ExpLog L)
    (w X : L) : ∀ e : ExprK K,
    e.eval (scaleHom σ w) (S.scale w) (Scaled.of X) = Scaled.of (e.eval σ S X) ∧
    (e.Defined (scaleHom σ w) (S.scale w) (Scaled.of X) ↔ e.Defined σ S X)
  | .x => ⟨rfl, Iff.rfl⟩
  | .cst c => ⟨rfl, Iff.rfl⟩
  | .add a b => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    obtain ⟨hb, hb'⟩ := exprK_eval_scale σ S w X b
    exact ⟨by simp only [ExprK.eval, ha, hb]; simp only [scaled_of_eq, map_add], by
      simp only [ExprK.Defined, ha', hb']⟩
  | .mul a b => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    obtain ⟨hb, hb'⟩ := exprK_eval_scale σ S w X b
    exact ⟨by simp only [ExprK.eval, ha, hb]; simp only [scaled_of_eq, map_mul], by
      simp only [ExprK.Defined, ha', hb']⟩
  | .neg a => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    exact ⟨by simp only [ExprK.eval, ha]; simp only [scaled_of_eq, map_neg], by
      simp only [ExprK.Defined, ha']⟩
  | .inv a => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    refine ⟨by simp only [ExprK.eval, ha]; simp only [scaled_of_eq, map_inv₀], ?_⟩
    simp only [ExprK.Defined, ha', ha, ne_eq, scaled_of_eq_zero]
  | .zpow a k => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    refine ⟨by simp only [ExprK.eval, ha]; simp only [scaled_of_eq, map_zpow₀], ?_⟩
    simp only [ExprK.Defined, ha', ha, ne_eq, scaled_of_eq_zero]
  | .exp a => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    refine ⟨by simp only [ExprK.eval, ha]; rfl, ?_⟩
    simp only [ExprK.Defined, ha', ha]
    exact Iff.rfl
  | .log a => by
    obtain ⟨ha, ha'⟩ := exprK_eval_scale σ S w X a
    refine ⟨by simp only [ExprK.eval, ha]; rfl, ?_⟩
    simp only [ExprK.Defined, ha', ha]
    exact Iff.rfl

end Risch.Trig
