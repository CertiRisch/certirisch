import Risch.JacK.PairDisc
import Risch.JacK.FixedPoint
import Risch.JacK.PatternCore

/-!
# ADR 0027 K3 (M-1): Weierstrass discs

At a Weierstrass centre `r̃` (`f(r̃) = 0`, `f′(r̃)` a unit) the parameter is `s = y`, and
`x = r̃ + S(s²)` with `f(r̃ + S(w)) = w` (`exists_wexp`). Here: in the open unit disc, `F(T) = f(r̃ + T)`
is injective (`F(T) − F(T′) = (T − T′)·unit`, `wdisc_inj`), so a point `α` of the disc is recovered
from `f(α)`: evaluated at `s₀` with `s₀² = f(α)`, the expansion gives back `α`.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- An integral polynomial over `𝕂` with a unit constant coefficient has no root in the open disc. -/
lemma one_le_norm_of_root_unitK {G : 𝕂[X]} (hG : IntPoly G) (h0 : ‖G.coeff 0‖ = 1) {β : 𝕂}
    (hβ : G.eval β = 0) : 1 ≤ ‖β‖ := by
  by_contra hlt
  push Not at hlt
  have hev : G.eval β = G.coeff 0 + ∑ i ∈ Finset.range G.natDegree, G.coeff (i + 1) * β ^ (i + 1) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range G.natDegree, G.coeff (i + 1) * β ^ (i + 1)‖ < ‖G.coeff 0‖ := by
    rw [h0]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖β‖) (norm_nonneg _) fun i _ => ?_) hlt
    rw [norm_mul, norm_pow]
    calc ‖G.coeff (i + 1)‖ * ‖β‖ ^ (i + 1) ≤ 1 * ‖β‖ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (hG _) (by positivity)
      _ ≤ ‖β‖ := by
          rw [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
  have heq : ‖G.eval β‖ = ‖G.coeff 0‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero, h0] at heq
  exact zero_ne_one heq

local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma intPoly_map_zp (f : ℤ_[p][X]) : IntPoly (f.map ψ) := fun k => by
  rw [coeff_map, norm_algebraMap_zp]; exact PadicInt.norm_le_one _

/-- **`f` is injective on the open disc of a simple root** (`f′(r)` a unit). -/
theorem wdisc_inj {f : ℤ_[p][X]} {r : ℤ_[p]} (hu : IsUnit (f.derivative.eval r)) {α α' : 𝕂}
    (hα : ‖α - ψ r‖ < 1) (hα' : ‖α' - ψ r‖ < 1) (h : (f.map ψ).eval α = (f.map ψ).eval α') :
    α = α' := by
  by_contra hne
  have hr1 : ‖ψ r‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hα1 : ‖α‖ ≤ 1 := norm_le_one_of_disc hr1 hα
  set F := f.map ψ
  set T := taylor α F
  have hTint : IntPoly T := fun k => by
    rw [taylor_coeff, hasseDeriv_map]
    exact norm_eval_le_one (intPoly_map_zp _) hα1
  -- `T = X·T₁ + T(0)`, `T(0) = F(α)`, `T₁(0) = F′(α)`, a unit
  set T₁ := T.divX
  have hT₁int : IntPoly T₁ := fun k => by rw [coeff_divX]; exact hTint _
  have hT₁0 : ‖T₁.coeff 0‖ = 1 := by
    rw [coeff_divX, zero_add, taylor_coeff_one]
    have hd : IntPoly (F.derivative) := by
      rw [show F.derivative = (f.derivative).map ψ from (derivative_map f ψ)]
      exact intPoly_map_zp _
    refine norm_eq_one_of_rd_ne_zero (norm_eval_le_one hd hα1) ?_
    rw [rd_eval hd hα1, (rd_eq_iff hα1 hr1).2 hα, ← rd_eval hd hr1,
      show F.derivative = (f.derivative).map ψ from (derivative_map f ψ), eval_map_algebraMap]
    intro h0
    have hn : ‖ψ (f.derivative.eval r)‖ = 1 := by
      rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hu
    rw [show aeval (ψ r) f.derivative = ψ (f.derivative.eval r) by
      rw [aeval_algebraMap_apply]; rfl, rd_eq_zero_iff hn.le, hn] at h0
    exact lt_irrefl _ h0
  -- `T(α′ − α) = F(α′)`, so `T₁(α′ − α) = 0`
  have hT : T.eval (α' - α) = F.eval α' := by rw [taylor_eval, sub_add_cancel]
  have hsplit := divX_mul_X_add T
  have hT0 : T.coeff 0 = F.eval α := by rw [taylor_coeff_zero]
  have hroot : T₁.eval (α' - α) = 0 := by
    have := congrArg (eval (α' - α)) hsplit
    rw [eval_add, eval_mul, eval_X, eval_C, hT, hT0, ← h, add_eq_right] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hne))
  have h1 := one_le_norm_of_root_unitK hT₁int hT₁0 hroot
  have h2 : ‖α' - α‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (α' - ψ r) (-(α - ψ r))
    rw [norm_neg, show α' - ψ r + -(α - ψ r) = α' - α by ring] at this
    exact lt_of_le_of_lt this (max_lt hα' hα)
  linarith

end Risch.JacK
