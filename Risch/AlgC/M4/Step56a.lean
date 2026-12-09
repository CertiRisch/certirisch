import Risch.AlgC.M4.Step234e

/-!
# ADR 0062 PK′, steps 5–6 (part a): A's branch over `ℤ_p`

Under H10 (`F_y(A)` a `p`-unit), Hensel in `ℤ_p⟦t⟧` gives `Y ∈ ℤ_p⟦t⟧` with `F(x_A + t, Y(t)) = 0` and `Y(0) = y_A`.
`sheetZ a = a(x_A + t, Y(t))` is a ring homomorphism `ℤ_p[x][y] → ℤ_p⟦t⟧`. Re-centred at `t₀` (`‖t₀‖ < 1`),
`(x_A + t₀ + u, Y(t₀ + u))` is a local parametrization of the curve (velocity `1` in `x`), so `orderAt t₀ (sheetZ a)`
is the order of `a` along it.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- `a ↦ a(x₀ + t, Y(t))`, `ℤ_p[x][y] → ℤ_p⟦t⟧`. -/
noncomputable def sheetZ (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) : Biv p →+* PowerSeries ℤ_[p] :=
  (Polynomial.evalRingHom Y).comp (mapRingHom (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C x₀))))

theorem sheetZ_apply (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) : sheetZ x₀ Y a = (shiftT x₀ a).eval Y := rfl

theorem shiftT_map_cc (x₀ : ℤ_[p]) (a : Biv p) :
    (shiftT x₀ a).map PowerSeries.constantCoeff = a.map (evalRingHom x₀) := by
  rw [shiftT, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coeToPowerSeries.ringHom_apply,
    coe_evalRingHom]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem cc_sheetZ (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) :
    PowerSeries.constantCoeff (sheetZ x₀ Y a) = (a.map (evalRingHom x₀)).eval (PowerSeries.constantCoeff Y) := by
  rw [sheetZ_apply, ← shiftT_map_cc, eval_map, eval₂_at_apply]

/-- **A's branch over `ℤ_p`** (Hensel in `ℤ_p⟦t⟧`, `F_y(A)` a unit). -/
theorem exists_branchZp (F : Biv p) (x₀ y₀ : ℤ_[p]) (h0 : (F.map (evalRingHom x₀)).eval y₀ = 0)
    (h1 : IsUnit (((derivative F).map (evalRingHom x₀)).eval y₀)) :
    ∃ Y : PowerSeries ℤ_[p], sheetZ x₀ Y F = 0 ∧ PowerSeries.constantCoeff Y = y₀ := by
  set G := shiftT x₀ F
  have hspan : ∀ f : PowerSeries ℤ_[p], f ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} ↔
      PowerSeries.constantCoeff f = 0 := fun f => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have h₁ : G.eval (PowerSeries.C y₀) ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} := by
    rw [hspan]
    have := cc_sheetZ x₀ (PowerSeries.C y₀) F
    rw [PowerSeries.constantCoeff_C, h0] at this
    exact this
  have h₂ : IsUnit (G.derivative.eval (PowerSeries.C y₀)) := by
    have hd : G.derivative = shiftT x₀ (derivative F) := by simp only [G, shiftT, derivative_map]
    rw [hd, PowerSeries.isUnit_iff_constantCoeff]
    have := cc_sheetZ x₀ (PowerSeries.C y₀) (derivative F)
    rw [PowerSeries.constantCoeff_C] at this
    rw [← sheetZ_apply, this]; exact h1
  obtain ⟨Y, hY, hY'⟩ := exists_root_of_isAdicComplete _ G _ h₁ h₂
  refine ⟨Y, hY, ?_⟩
  rw [hspan, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hY'
  exact hY'

theorem evalSer_eq_shiftC (x₁ : ℂ_[p]) (a : Biv p) (Ys : PowerSeries ℂ_[p]) :
    (shiftC x₁ a).eval Ys = evalSer a (PowerSeries.C x₁ + PowerSeries.X) Ys := by
  rw [shiftC, evalSer]
  congr 2
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp [add_comm]

/-- Re-centring the sheet is evaluating along the re-centred branch. -/
theorem recentre_sheetZ (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) :
    recentre t₀ (sheetZ x₀ Y a) = evalSer a (PowerSeries.C (jz x₀ + t₀) + PowerSeries.X) (recentreHom t₀ ht Y) := by
  rw [← evalSer_eq_shiftC, ← shiftT_recentre t₀ ht, sheetZ_apply, eval_map, eval₂_at_apply]
  rfl

/-- The re-centred branch is a local parametrization. -/
theorem parAt_sheetZ (F : Biv p) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p])
    (hY : sheetZ x₀ Y F = 0) :
    ParAt F (jz x₀ + t₀) (PowerSeries.constantCoeff (recentreHom t₀ ht Y))
      (PowerSeries.C (jz x₀ + t₀) + PowerSeries.X) (recentreHom t₀ ht Y) := by
  refine ⟨by simp, rfl, ?_, Or.inl (by simp)⟩
  rw [← recentre_sheetZ, hY]
  exact (map_zero (recentreHom t₀ ht))

theorem orderAt_sheetZ (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) :
    orderAt t₀ (sheetZ x₀ Y a) =
      (evalSer a (PowerSeries.C (jz x₀ + t₀) + PowerSeries.X) (recentreHom t₀ ht Y)).order := by
  rw [orderAt, recentre_sheetZ t₀ ht]

/-- The sheet mod `p`. -/
theorem sheetZ_red (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (a : Biv p) :
    PowerSeries.map PadicInt.toZMod (sheetZ x₀ Y a) =
      (shiftZ (PadicInt.toZMod x₀) (redB a)).eval (PowerSeries.map PadicInt.toZMod Y) := by
  rw [sheetZ_apply, ← shiftT_red, eval_map, eval₂_at_apply]

end Risch.AlgC.M4
