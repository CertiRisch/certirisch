import Risch

/-!
# ADR 0008, S1: sanity tests for expressions and the formal model

* **`subterms`** is children first, deduplicated, `e` last; `conditions` lists one condition per
  `inv`, negative `zpow`, `exp` and `log` (and none for a nonnegative `zpow`).
* **The tower model is not trivial**: on `ℚ(x)(log x)`, `log x` is defined with value `t`, and
  `exp(log x)` is defined with value `x`; on `ℚ(x)(eˣ)`, `exp x` is `t`.
* **It is not everything** (negative controls): on `ℚ(x)` itself (no steps), `log x` and `exp x`
  are undefined (`P = {1}`, `A = 0`); on `ℚ(x)(log x)`, `log 2` is undefined (`2 ∉ P`).
* **`defined_iff_conditions`** on a concrete expression, both ways.
-/

namespace Risch.Test.BuildModel

open Risch Risch.Build
open scoped Differential

/-! ## `subterms` and `conditions` (evaluated) -/

#guard (Expr.add (.log .x) (.log .x)).subterms = [.x, .log .x, .add (.log .x) (.log .x)]
#guard (Expr.exp (.inv .x)).conditions = [.nonzero .x, .expArg (.inv .x)]
#guard (Expr.zpow .x 2).conditions = []
#guard (Expr.zpow .x (-2)).conditions = [.nonzero .x]

/-! ## The tower model on `ℚ(x)(log x)` -/

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

theorem logX_regular : IsRegularTower logX :=
  IsRegularTower.base.snoc_log (Lvl.x_ne_zero 0) fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- `x = ρ₁` and `t = θ₁` in the model's terms. -/
theorem logX_x : Lvl.x 1 = zprod (fun _ => 1) logX.rad := by
  simp only [zprod, Finset.univ_unique, Finset.prod_singleton, zpow_one]; rfl

theorem logX_t : Lvl.t 0 = zcomb (fun _ => 1) logX.theta := by
  simp only [zcomb, Finset.univ_unique, Finset.sum_singleton, Int.cast_one, one_mul]; rfl

/-- `log x` is defined in the tower model, with value `t`. -/
example : let _ : Differential (Lvl 1) := ⟨logX.D⟩
    (Expr.log .x).Defined (towerExpLog logX logX_regular) (Lvl.x 1) ∧
    (Expr.log .x).eval (towerExpLog logX logX_regular) (Lvl.x 1) = Lvl.t 0 := by
  let _ : Differential (Lvl 1) := ⟨logX.D⟩
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · simp only [Expr.eval]; rw [logX_x]; exact ofFamilies_mem_P _
  · simp only [Expr.eval]; rw [logX_x, logX_t]; exact ofFamilies_Lg _

/-- `exp(log x)` is defined, with value `x`. -/
example : let _ : Differential (Lvl 1) := ⟨logX.D⟩
    (Expr.exp (.log .x)).Defined (towerExpLog logX logX_regular) (Lvl.x 1) ∧
    (Expr.exp (.log .x)).eval (towerExpLog logX logX_regular) (Lvl.x 1) = Lvl.x 1 := by
  let _ : Differential (Lvl 1) := ⟨logX.D⟩
  have hLg : (towerExpLog logX logX_regular).Lg (Lvl.x 1) = Lvl.t 0 := by
    rw [logX_x, logX_t]; exact ofFamilies_Lg _
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · simp only [Expr.eval]; rw [logX_x]; exact ofFamilies_mem_P _
  · simp only [Expr.eval]; rw [hLg, logX_t]; exact ofFamilies_mem_A _
  · simp only [Expr.eval]; rw [hLg, logX_t, logX_x]; exact ofFamilies_E _

/-- **Negative control:** `log 2` is undefined in the tower model on `ℚ(x)(log x)`: `2 = xᵏ`
has no solution. -/
example : let _ : Differential (Lvl 1) := ⟨logX.D⟩
    ¬ (Expr.log (.rat 2)).Defined (towerExpLog logX logX_regular) (Lvl.x 1) := by
  intro _
  rintro ⟨-, k, hk⟩
  simp only [Expr.eval] at hk
  -- `xᵏ = 2`: the logarithmic derivative gives `k/x = 0`, so `k = 0` and `1 = 2`
  have hD := congrArg logX.D hk
  have h1 := deriv_zprod (θ := logX.theta) (fun j => (Tower.rad_spec logX j).1)
    (fun j => rad_hD logX j) k
  change logX.D _ = _ at h1
  rw [hk, show logX.D ((2 : ℚ) : Lvl 1) = 0 from derivation_ratCast _ _] at h1
  have h2 : logX.D (zcomb k logX.theta) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (by norm_num)
  have hk0 := zcomb_theta_hw logX logX_regular k h2
  rw [hk0, zprod_zero] at hk
  norm_num at hk

/-- **Negative control:** with no steps (`ℚ(x)`), `log x` is undefined: `P = {1}`. -/
example : let _ : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    ¬ (Expr.log .x).Defined (towerExpLog .base IsRegularTower.base) (Lvl.x 0) := by
  intro _
  rintro ⟨-, k, hk⟩
  simp only [Expr.eval, zprod, Finset.univ_eq_empty, Finset.prod_empty] at hk
  exact absurd (congrArg (Tower.base : Tower 0).D hk) (by
    rw [Tower.D_base_x, Derivation.map_one_eq_zero]; exact zero_ne_one)

/-- **Negative control:** with no steps, `exp x` is undefined: `A = 0`. -/
example : let _ : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    ¬ (Expr.exp .x).Defined (towerExpLog .base IsRegularTower.base) (Lvl.x 0) := by
  intro _
  rintro ⟨-, k, hk⟩
  change zcomb k (Tower.base : Tower 0).theta = Lvl.x 0 at hk
  simp only [zcomb, Finset.univ_eq_empty, Finset.sum_empty] at hk
  exact Lvl.x_ne_zero 0 hk.symm

/-! ## `defined_iff_conditions`, both ways, in the trivial structure -/

/-- `exp 0` is defined in the trivial structure (its only condition, `0 ∈ A`, holds). -/
example {L : Type} [Field L] [Differential L] (X : L) :
    (Expr.exp (.rat 0)).Defined (ExpLog.trivial L) X := by
  rw [Expr.defined_iff_conditions]
  intro c hc
  have : c = .expArg (.rat 0) := by simpa [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] using hc
  subst this
  simp [Expr.Cond.Holds, Expr.eval, ExpLog.trivial]

/-- `exp 1` is not (`1 ∉ A = 0`): the listed condition fails. -/
example {L : Type} [Field L] [Differential L] [CharZero L] (X : L) :
    ¬ (Expr.exp (.rat 1)).Defined (ExpLog.trivial L) X := by
  rw [Expr.defined_iff_conditions]
  intro h
  have := h (.expArg (.rat 1)) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
  simp [Expr.Cond.Holds, Expr.eval, ExpLog.trivial] at this

end Risch.Test.BuildModel
