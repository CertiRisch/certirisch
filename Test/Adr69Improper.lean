import Risch.Analytic.Improper

/-!
# ADR 0069 item 1: tests (improper integrals over `ℝ`)

I-G on `1/(1 + t²)` (agrees with Mathlib's `integral_univ_inv_one_add_sq`) and on `2/(t² + 3)` (the `e_t` of
`1/(2 + cos x)`: `2π/√3`, equal to `cos_period`'s period integral); the degenerate bound `M = 0`. The composed path
tests on the run (I-R and I-T on `routeTrig3`'s certificate) are in `Test/Kernel/Adr66Trig.lean`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6r.TestsImproper

open Risch.Analytic.A6r

/-- **I-G on `1/(1 + t²)`:** `π`, as Mathlib's own value. -/
theorem arctan_improper : ∫ t : ℝ, (1 + t ^ 2)⁻¹ = Real.pi := by
  have hH : ∀ t : ℝ, HasDerivAt Real.arctan (1 + t ^ 2)⁻¹ t := fun t => by
    simpa [one_div] using Real.hasDerivAt_arctan t
  have hc : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    positivity
  obtain ⟨-, h⟩ := integral_of_bound hH hc (M := 1) (fun t => by
    rw [abs_of_pos (by positivity), one_div]) (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  rw [h]; ring

/-- Mathlib's value, for comparison with `arctan_improper`. -/
example : ∫ t : ℝ, (1 + t ^ 2)⁻¹ = Real.pi := integral_univ_inv_one_add_sq

/-- **I-G on `e_t = 2/(t² + 3)`:** `2π/√3`, the period integral of `1/(2 + cos x)` (`cos_period`). -/
theorem cos_et_improper : ∫ t : ℝ, 2 / (t ^ 2 + 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hH : ∀ t, HasDerivAt (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (2 / (t ^ 2 + 3)) t := by
    intro t
    refine (((hasDerivAt_id t).div_const (Real.sqrt 3)).arctan.const_mul (2 / Real.sqrt 3)).congr_deriv ?_
    simp only [id]
    field_simp
    rw [h33]; ring
  have hp : Tendsto (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) atTop
      (𝓝 (Real.pi / Real.sqrt 3)) := by
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const h3)).const_mul (2 / Real.sqrt 3)
    refine (this.congr fun t => rfl).trans (le_of_eq (by congr 1; field_simp))
  have hm : Tendsto (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) atBot
      (𝓝 (-(Real.pi / Real.sqrt 3))) := by
    have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atBot_div_const h3)).const_mul (2 / Real.sqrt 3)
    refine (this.congr fun t => rfl).trans (le_of_eq (by congr 1; field_simp))
  have hc : Continuous fun t : ℝ => 2 / (t ^ 2 + 3) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun t => by positivity
  obtain ⟨-, h⟩ := integral_of_bound hH hc (M := 2) (fun t => by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) hm hp
  rw [h]; ring

/-- **Degenerate bound `M = 0`:** it forces `h = 0`, and I-G gives `∫ = 0 = Lp − Lm` for a constant `H`. -/
theorem zero_bound (k : ℝ) : ∫ _ : ℝ, (0 : ℝ) = k - k := by
  obtain ⟨-, h⟩ := integral_of_bound (H := fun _ => k) (h := fun _ => 0) (fun t => hasDerivAt_const t k)
    continuous_const (M := 0) (fun _ => by simp) tendsto_const_nhds tendsto_const_nhds
  exact h

end Risch.Analytic.A6r.TestsImproper

#print axioms Risch.Analytic.A6r.TestsImproper.arctan_improper
#print axioms Risch.Analytic.A6r.TestsImproper.cos_et_improper
#print axioms Risch.Analytic.A6r.TestsImproper.zero_bound
