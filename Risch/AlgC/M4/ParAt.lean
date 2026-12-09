import Risch.AlgC.M4.L6Defs
import Risch.AlgC.M4.Hensel
import Mathlib.Algebra.Polynomial.Bivariate

/-! # ADR 0062: Lemma 6′, S7–S8 (local parametrizations; statements signed off provisionally, 2026-12-08) -/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]


/-! ### Evaluation as ring homomorphisms -/

/-- `a ↦ a(X(v), Y(v))` as a ring homomorphism. -/
noncomputable def evalHom (Xs Ys : PowerSeries ℂ_[p]) : Biv p →+* PowerSeries ℂ_[p] :=
  eval₂RingHom (eval₂RingHom (PowerSeries.C.comp jz) Xs) Ys

theorem evalSer_eq_evalHom (a : Biv p) (Xs Ys : PowerSeries ℂ_[p]) : evalSer a Xs Ys = evalHom Xs Ys a := by
  simp only [evalSer, evalHom, eval_map, coe_eval₂RingHom]

/-- `a ↦ a(x, y)` as a ring homomorphism. -/
noncomputable def ptHom (x y : ℂ_[p]) : Biv p →+* ℂ_[p] := eval₂RingHom (eval₂RingHom jz x) y

theorem evalPt_eq_ptHom (a : Biv p) (x y : ℂ_[p]) : evalPt a x y = ptHom x y a := by
  simp only [evalPt, ptHom, eval_map, coe_eval₂RingHom]

theorem constantCoeff_evalSer (a : Biv p) (Xs Ys : PowerSeries ℂ_[p]) :
    PowerSeries.constantCoeff (evalSer a Xs Ys) =
      evalPt a (PowerSeries.constantCoeff Xs) (PowerSeries.constantCoeff Ys) := by
  rw [evalSer_eq_evalHom, evalPt_eq_ptHom, ← RingHom.comp_apply]
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_ <;>
    first | (ext; simp [evalHom, ptHom]) | simp [evalHom, ptHom]

theorem evalSer_swap (a : Biv p) (Xs Ys : PowerSeries ℂ_[p]) :
    evalSer (Bivariate.swap a) Xs Ys = evalSer a Ys Xs := by
  rw [evalSer_eq_evalHom, evalSer_eq_evalHom]
  show ((evalHom Xs Ys).comp (Bivariate.swap (R := ℤ_[p])).toRingEquiv.toRingHom) a = evalHom Ys Xs a
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r; simp [evalHom, Bivariate.swap_C_C]
  · simp [evalHom, Bivariate.swap_X]
  · simp [evalHom, Bivariate.swap_Y]

theorem evalPt_swap (a : Biv p) (x y : ℂ_[p]) : evalPt (Bivariate.swap a) x y = evalPt a y x := by
  rw [evalPt_eq_ptHom, evalPt_eq_ptHom]
  show ((ptHom x y).comp (Bivariate.swap (R := ℤ_[p])).toRingEquiv.toRingHom) a = ptHom y x a
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r; simp [ptHom, Bivariate.swap_C_C]
  · simp [ptHom, Bivariate.swap_X]
  · simp [ptHom, Bivariate.swap_Y]

theorem coeff_derivX (a : Biv p) (i : ℕ) : (derivX a).coeff i = derivative (a.coeff i) := by
  classical
  simp only [derivX, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem derivX_add (a b : Biv p) : derivX (a + b) = derivX a + derivX b := by
  ext1 i; simp [coeff_derivX]

theorem derivX_monomial (n : ℕ) (f : Polynomial ℤ_[p]) : derivX (monomial n f) = monomial n (derivative f) := by
  ext1 i; simp only [coeff_derivX, coeff_monomial]; split_ifs <;> simp

/-- `∂(swap a)/∂y` at `(y, x)` is `∂a/∂x` at `(x, y)`. -/
theorem evalPt_derivative_swap (a : Biv p) (x y : ℂ_[p]) :
    evalPt (derivative (Bivariate.swap a)) y x = evalPt (derivX a) x y := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, derivative_add, derivX_add, evalPt_eq_ptHom, map_add, ← evalPt_eq_ptHom,
      ← evalPt_eq_ptHom, hf, hg, evalPt_eq_ptHom, evalPt_eq_ptHom (derivX g), ← map_add, ← evalPt_eq_ptHom]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [show monomial n (f + g) = monomial n f + monomial n g from map_add _ _ _, map_add, derivative_add, derivX_add, evalPt_eq_ptHom, map_add,
        ← evalPt_eq_ptHom, ← evalPt_eq_ptHom, hf, hg, evalPt_eq_ptHom, evalPt_eq_ptHom (derivX _), ← map_add,
        ← evalPt_eq_ptHom, derivX_monomial, derivX_monomial]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial, derivative_monomial, derivX_monomial, derivative_monomial,
        evalPt_eq_ptHom, evalPt_eq_ptHom]
      simp only [ptHom, coe_eval₂RingHom, eval₂_monomial, map_mul, map_natCast]
      ring

/-! ### S7 -/

theorem mem_span_X_iff (f : PowerSeries ℂ_[p]) :
    f ∈ Ideal.span {(PowerSeries.X : PowerSeries ℂ_[p])} ↔ PowerSeries.constantCoeff f = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- The branch in `y` over `x = x₀ + v`, where `∂F/∂y ≠ 0` (Hensel in `ℂ_p⟦v⟧`). -/
theorem exists_branch_y (F : Biv p) (x₀ η : ℂ_[p]) (h0 : evalPt F x₀ η = 0)
    (hy : evalPt (derivative F) x₀ η ≠ 0) :
    ∃ Ys : PowerSeries ℂ_[p], PowerSeries.constantCoeff Ys = η ∧
      evalSer F (PowerSeries.C x₀ + PowerSeries.X) Ys = 0 := by
  set G := F.map (eval₂RingHom (PowerSeries.C.comp jz) (PowerSeries.C x₀ + PowerSeries.X)) with hG
  have hcc : PowerSeries.constantCoeff (PowerSeries.C x₀ + PowerSeries.X : PowerSeries ℂ_[p]) = x₀ := by simp
  have h₁ : G.eval (PowerSeries.C η) ∈ Ideal.span {(PowerSeries.X : PowerSeries ℂ_[p])} := by
    rw [mem_span_X_iff]
    have := constantCoeff_evalSer F (PowerSeries.C x₀ + PowerSeries.X) (PowerSeries.C η)
    rw [hcc, PowerSeries.constantCoeff_C, h0] at this
    exact this
  have h₂ : IsUnit (G.derivative.eval (PowerSeries.C η)) := by
    rw [hG, derivative_map, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have := constantCoeff_evalSer (derivative F) (PowerSeries.C x₀ + PowerSeries.X) (PowerSeries.C η)
    rw [hcc, PowerSeries.constantCoeff_C] at this
    rw [← this] at hy
    exact hy
  obtain ⟨Ys, hYs, hYs'⟩ := exists_root_of_isAdicComplete _ G _ h₁ h₂
  refine ⟨Ys, ?_, hYs⟩
  rw [mem_span_X_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hYs'
  exact hYs'

/-- **M4-L6′-S7.** Every point of a smooth curve has a local parametrization. -/
theorem exists_parAt (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) (h : evalPt F x₀ η = 0) :
    ∃ Xs Ys : PowerSeries ℂ_[p], ParAt F x₀ η Xs Ys := by
  rcases hF x₀ η h with hx | hy
  · -- `∂F/∂x ≠ 0`: the branch in `x` over `y = η + v`, through `swap`
    obtain ⟨Xs, hXs, hev⟩ := exists_branch_y (Bivariate.swap F) η x₀ (by rw [evalPt_swap]; exact h)
      (by rw [evalPt_derivative_swap]; exact hx)
    refine ⟨Xs, PowerSeries.C η + PowerSeries.X, hXs, by simp, ?_, Or.inr (by simp)⟩
    rw [← evalSer_swap]; exact hev
  · obtain ⟨Ys, hYs, hev⟩ := exists_branch_y F x₀ η h hy
    exact ⟨_, Ys, by simp, hYs, hev, Or.inl (by simp)⟩


/-! ### S8 -/

/-- Substituting a series of order exactly 1 preserves the order (Mathlib's compositional inverse). -/
theorem order_subst_eq (f τ : PowerSeries ℂ_[p]) (hτ0 : PowerSeries.constantCoeff τ = 0)
    (hτ1 : PowerSeries.coeff 1 τ ≠ 0) : PowerSeries.order (f.subst τ) = f.order := by
  refine le_antisymm ?_ (PowerSeries.le_order_subst_left' (φ := f) hτ0)
  have hu : IsUnit (PowerSeries.coeff 1 τ) := isUnit_iff_ne_zero.mpr hτ1
  set σ := τ.substInvOfIsUnit hu
  have hσ : PowerSeries.HasSubst σ := PowerSeries.HasSubst.substInvOfIsUnit τ hu
  have hτ : PowerSeries.HasSubst τ := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  have hback : PowerSeries.subst σ (PowerSeries.subst τ f) = f := by
    rw [PowerSeries.subst_comp_subst_apply hτ hσ, PowerSeries.subst_substInvOfIsUnit_right τ hτ0 hu,
      PowerSeries.X_subst]
  calc PowerSeries.order (f.subst τ)
      ≤ PowerSeries.order (PowerSeries.subst σ (PowerSeries.subst τ f)) :=
        PowerSeries.le_order_subst_left' (PowerSeries.constantCoeff_substInvOfIsUnit τ hu)
    _ = f.order := by rw [hback]

/-- Substitution commutes with evaluation. -/
theorem subst_evalSer (a : Biv p) (A B τ : PowerSeries ℂ_[p]) (hτ0 : PowerSeries.constantCoeff τ = 0) :
    ((evalSer a A B).subst τ : PowerSeries ℂ_[p]) =
      evalSer a (A.subst τ : PowerSeries ℂ_[p]) (B.subst τ : PowerSeries ℂ_[p]) := by
  have hτ : PowerSeries.HasSubst τ := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  let ψ : PowerSeries ℂ_[p] →+* PowerSeries ℂ_[p] := (PowerSeries.substAlgHom hτ).toRingHom
  have hψ : ∀ g : PowerSeries ℂ_[p], ψ g = g.subst τ := fun g => by
    simp [ψ, PowerSeries.coe_substAlgHom]
  rw [← hψ, ← hψ, ← hψ, evalSer_eq_evalHom, evalSer_eq_evalHom, ← RingHom.comp_apply]
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext r
    simp only [evalHom, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [hψ, PowerSeries.subst_C]; rfl
  · simp [evalHom]
  · simp [evalHom]

/-- At a point where `∂F/∂y ≠ 0`, every parametrization is a reparametrization of the branch over
`x = x₀ + v`, by `τ = X(v) − x₀`, which has order exactly 1. -/
theorem parAt_reparam_y (F : Biv p) (x₀ η : ℂ_[p]) (hy : evalPt (derivative F) x₀ η ≠ 0)
    (Ys₀ : PowerSeries ℂ_[p]) (hY₀ : PowerSeries.constantCoeff Ys₀ = η)
    (hev₀ : evalSer F (PowerSeries.C x₀ + PowerSeries.X) Ys₀ = 0)
    (Xs Ys : PowerSeries ℂ_[p]) (h : ParAt F x₀ η Xs Ys) :
    PowerSeries.coeff 1 (Xs - PowerSeries.C x₀) ≠ 0 ∧
      ∀ a : Biv p, evalSer a Xs Ys =
        ((evalSer a (PowerSeries.C x₀ + PowerSeries.X) Ys₀).subst (Xs - PowerSeries.C x₀) :
          PowerSeries ℂ_[p]) := by
  obtain ⟨hX, hY, hev, hvel⟩ := h
  set τ := Xs - PowerSeries.C x₀ with hτdef
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by simp [τ, hX]
  have hτ : PowerSeries.HasSubst τ := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  have hXs : ((PowerSeries.C x₀ + PowerSeries.X : PowerSeries ℂ_[p]).subst τ : PowerSeries ℂ_[p]) = Xs := by
    rw [PowerSeries.subst_add hτ, PowerSeries.subst_C, PowerSeries.subst_X hτ]
    exact add_sub_cancel _ _
  have hcomm : ∀ a : Biv p, ((evalSer a (PowerSeries.C x₀ + PowerSeries.X) Ys₀).subst τ : PowerSeries ℂ_[p]) =
      evalSer a Xs (Ys₀.subst τ) := fun a => by rw [subst_evalSer _ _ _ _ hτ0, hXs]
  -- uniqueness of the branch through `η` over `X(v)`
  have hYeq : Ys = (Ys₀.subst τ : PowerSeries ℂ_[p]) := by
    set G := F.map (eval₂RingHom (PowerSeries.C.comp jz) Xs)
    have hcc : PowerSeries.constantCoeff (Ys₀.subst τ : PowerSeries ℂ_[p]) = η := by
      rw [← hY₀]; exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero hτ0 Ys₀
    refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := G) hev ?_ ?_ ?_
    · show evalSer F Xs (Ys₀.subst τ) = 0
      rw [← hcomm, hev₀, ← PowerSeries.coe_substAlgHom hτ, map_zero]
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hY, hcc, sub_self]
      exact not_isUnit_zero
    · rw [derivative_map, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      have := constantCoeff_evalSer (derivative F) Xs Ys
      rw [hX, hY] at this
      exact this ▸ hy
  refine ⟨fun h1 => ?_, fun a => by rw [hcomm, hYeq]⟩
  -- order `τ ≥ 2` would force `Y'(0) = 0` as well
  have hτ2 : (2 : ℕ∞) ≤ τ.order := by
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    interval_cases i
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hτ0
    · exact h1
  have hg0 : PowerSeries.constantCoeff (Ys₀ - PowerSeries.C η) = 0 := by simp [hY₀]
  have hg1 : (1 : ℕ∞) ≤ (Ys₀ - PowerSeries.C η).order :=
    Order.one_le_iff_ne_zero.mpr (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hg0)
  have hord : (2 : ℕ∞) ≤ PowerSeries.order ((Ys₀ - PowerSeries.C η).subst τ) := by
    rw [PowerSeries.order_eq_order]
    refine le_trans ?_ (PowerSeries.le_order_subst τ hτ _)
    rw [← PowerSeries.order_eq_order]
    calc (2 : ℕ∞) = 2 * 1 := by norm_num
      _ ≤ τ.order * (Ys₀ - PowerSeries.C η).order := mul_le_mul' hτ2 hg1
  rw [PowerSeries.subst_sub hτ, PowerSeries.subst_C, ← hYeq] at hord
  have hY1 : PowerSeries.coeff 1 Ys = 0 := by
    have := PowerSeries.coeff_of_lt_order 1 (lt_of_lt_of_le (by norm_num) hord)
    rw [map_sub, show (MvPowerSeries.C η : PowerSeries ℂ_[p]) = PowerSeries.C η from rfl,
      PowerSeries.coeff_C] at this
    simpa using this
  have hX1 : PowerSeries.coeff 1 Xs = 0 := by
    rw [hτdef, map_sub, PowerSeries.coeff_C] at h1; simpa using h1
  rcases hvel with h' | h'
  · exact h' hX1
  · exact h' hY1

theorem order_eq_of_parAt_y (F : Biv p) (x₀ η : ℂ_[p]) (hy : evalPt (derivative F) x₀ η ≠ 0)
    (h0 : evalPt F x₀ η = 0) (Xs Ys : PowerSeries ℂ_[p]) (h : ParAt F x₀ η Xs Ys) (a : Biv p) :
    ∃ g : PowerSeries ℂ_[p], (evalSer a Xs Ys).order = g.order ∧
      ∀ Xs' Ys', ParAt F x₀ η Xs' Ys' → (evalSer a Xs' Ys').order = g.order := by
  obtain ⟨Ys₀, hY₀, hev₀⟩ := exists_branch_y F x₀ η h0 hy
  have key : ∀ Xs' Ys', ParAt F x₀ η Xs' Ys' →
      (evalSer a Xs' Ys').order = (evalSer a (PowerSeries.C x₀ + PowerSeries.X) Ys₀).order := by
    intro Xs' Ys' h'
    obtain ⟨h1, hrep⟩ := parAt_reparam_y F x₀ η hy Ys₀ hY₀ hev₀ Xs' Ys' h'
    rw [hrep a, order_subst_eq _ _ (by simp [h'.1]) h1]
  exact ⟨_, key Xs Ys h, key⟩

theorem parAt_swap (F : Biv p) (x₀ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (h : ParAt F x₀ η Xs Ys) :
    ParAt (Bivariate.swap F) η x₀ Ys Xs :=
  ⟨h.2.1, h.1, by rw [evalSer_swap]; exact h.2.2.1, h.2.2.2.symm⟩

/-- **M4-L6′-S8.** `ord_P(a)` does not depend on the parametrization. -/
theorem order_evalSer_parAt (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) (Xs Ys Xs' Ys' : PowerSeries ℂ_[p])
    (h : ParAt F x₀ η Xs Ys) (h' : ParAt F x₀ η Xs' Ys') (a : Biv p) :
    (evalSer a Xs Ys).order = (evalSer a Xs' Ys').order := by
  have h0 : evalPt F x₀ η = 0 := by
    have := constantCoeff_evalSer F Xs Ys
    rw [h.2.2.1, h.1, h.2.1, map_zero] at this
    exact this.symm
  rcases hF x₀ η h0 with hx | hy
  · obtain ⟨g, hg, hall⟩ := order_eq_of_parAt_y (Bivariate.swap F) η x₀
      (by rw [evalPt_derivative_swap]; exact hx) (by rw [evalPt_swap]; exact h0) Ys Xs
      (parAt_swap F x₀ η Xs Ys h) (Bivariate.swap a)
    rw [← evalSer_swap, ← evalSer_swap a Ys' Xs', hg, hall Ys' Xs' (parAt_swap F x₀ η Xs' Ys' h')]
  · obtain ⟨g, hg, hall⟩ := order_eq_of_parAt_y F x₀ η hy h0 Xs Ys h a
    rw [hg, hall Xs' Ys' h']

end Risch.AlgC.M4
