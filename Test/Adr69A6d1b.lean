import Risch.Analytic.FloorForm

/-!
# ADR 0069 stage A6d-1b: tests

`∫ dx/(2 + cos x)` with the floor-and-period formula: the antiderivative on all of `ℝ` (`cos_floor`, from A6d-1b-G),
the period integral `2π/√3` against the naive `0` (`cos_period`), the value at the chart point (`cos_chart_value`),
the classical wrong answer's jump (`cos_naive_jump`), and `oddSign` on degrees 1 and 2. The composed path test on the
run (A6d-1b-T and A6d-1b-P on `routeTrig3`'s certificate) is in `Test/Kernel/Adr66Trig.lean`, beside the kernel run it
needs.
-/

open Polynomial Filter Topology

noncomputable section

namespace Risch.Analytic.A6r.TestsA6d1b

open Risch.Analytic.A6r Filter Topology

/-- **Path test (A6d-1b-G, closed form):** `∫ dx/(2 + cos x)` with `H(t) = (2/√3)·arctan(t/√3)`, `Lm = −π/√3`,
`Lp = π/√3`, `P = 2π/√3`: the classical `(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ − π/√3`, up to the
constant, is an antiderivative on all of `ℝ`. -/
theorem cos_floor (x : ℝ) :
    HasDerivAt (floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))
      (2 * Real.pi / Real.sqrt 3) 1) (1 / (2 + Real.cos x)) x := by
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
    convert this using 1
    · funext t; rfl
    · congr 1; field_simp
  have hm : Tendsto (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) atBot
      (𝓝 (-(Real.pi / Real.sqrt 3))) := by
    have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atBot_div_const h3)).const_mul (2 / Real.sqrt 3)
    convert this using 1
    · funext t; rfl
    · congr 1; field_simp
  have hP : 2 * Real.pi / Real.sqrt 3 = Real.pi / Real.sqrt 3 - -(Real.pi / Real.sqrt 3) := by ring
  rw [hP]
  refine floorForm_hasDerivAt (q := 1) (f := fun x => 1 / (2 + Real.cos x)) (by norm_num) hH hm hp ?_ (fun y hc => ?_) x
  · exact continuous_const.div (continuous_const.add Real.continuous_cos) fun y =>
      ne_of_gt (by have := Real.neg_one_le_cos y; show (0:ℝ) < 2 + Real.cos y; linarith)
  · simp only [Rat.cast_one, one_mul] at hc ⊢
    have hx : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
      rw [show y = 2 * (y / 2) by ring, Real.cos_two_mul]; ring_nf
    have hs : Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    rw [Real.tan_eq_sin_div_cos, hx]
    have hd2 : Real.sin (y / 2) ^ 2 + 3 * Real.cos (y / 2) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg (Real.cos (y / 2)), sq_pos_of_ne_zero hc]
    field_simp
    rw [show Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 * 3 = 2 + (2 * Real.cos (y / 2) ^ 2 - 1) by linarith,
      div_self (by nlinarith [sq_nonneg (Real.cos (y / 2))] : (2 + (2 * Real.cos (y / 2) ^ 2 - 1)) ≠ 0)]
    linarith

/-- **Control:** `H ∘ tan` alone is not continuous at `π` (the classical wrong answer jumps by `−2π/√3`). -/
theorem cos_naive_jump :
    ¬ ContinuousAt (fun x => 2 / Real.sqrt 3 * Real.arctan (Real.tan (x / 2) / Real.sqrt 3)) Real.pi := by
  intro hc
  have h3 : 0 < Real.sqrt 3 := by positivity
  set G := fun x => 2 / Real.sqrt 3 * Real.arctan (Real.tan (x / 2) / Real.sqrt 3) with hG
  have hhalfL : Tendsto (fun x : ℝ => x / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < Real.pi)
      show x / 2 < Real.pi / 2; linarith
  have hhalfR : Tendsto (fun x : ℝ => x / 2 - Real.pi) (𝓝[>] Real.pi) (𝓝[>] (-(Real.pi / 2))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous fun x : ℝ => x / 2 - Real.pi := by fun_prop
      have := hcont.tendsto Real.pi
      rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : Real.pi < x)
      show -(Real.pi / 2) < x / 2 - Real.pi; linarith
  have hL : Tendsto G (𝓝[<] Real.pi) (𝓝 (Real.pi / Real.sqrt 3)) := by
    have := (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((Real.tendsto_tan_pi_div_two.comp hhalfL).atTop_div_const h3)).const_mul (2 / Real.sqrt 3))
    refine (this.congr fun x => rfl).trans (le_of_eq (by congr 1; field_simp))
  have hR : Tendsto G (𝓝[>] Real.pi) (𝓝 (-(Real.pi / Real.sqrt 3))) := by
    have := (((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((Real.tendsto_tan_neg_pi_div_two.comp hhalfR).atBot_div_const h3)).const_mul (2 / Real.sqrt 3))
    refine (this.congr fun x => ?_).trans (le_of_eq (by congr 1; field_simp))
    simp only [Function.comp_apply, hG]
    rw [Real.tan_periodic.sub_eq]
  have e1 := tendsto_nhds_unique hL (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique hR (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have : 0 < Real.pi / Real.sqrt 3 := by positivity
  linarith

/-- **Control:** the period integral is `2π/√3`, while the naive difference `H(tan π) − H(tan 0)` is `0`. -/
theorem cos_period : ∫ x in (0 : ℝ)..2 * Real.pi, 1 / (2 + Real.cos x) = 2 * Real.pi / Real.sqrt 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cos_floor x)
    ((continuous_const.div (continuous_const.add Real.continuous_cos) fun y =>
      ne_of_gt (by have := Real.neg_one_le_cos y; show (0:ℝ) < 2 + Real.cos y; linarith)).intervalIntegrable _ _)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have f1 : ⌊(2 * Real.pi + Real.pi) / (2 * Real.pi)⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  have f0 : ⌊Real.pi / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast; constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]; linarith
  simp only [floorForm, Rat.cast_one, one_mul, mul_zero, zero_add, zero_div, Real.cos_zero, Real.tan_zero]
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.tan_pi, f1, f0]
  norm_num

/-- **Path test (the chart point `x = π`):** the formula's value there is `Lm + P = π/√3`, the limit from both sides. -/
theorem cos_chart_value :
    floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))
      (2 * Real.pi / Real.sqrt 3) 1 Real.pi = Real.pi / Real.sqrt 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have f1 : ⌊(Real.pi + Real.pi) / (2 * Real.pi)⌋ = 1 := by
    rw [show (Real.pi + Real.pi) / (2 * Real.pi) = 1 by field_simp; ring]; simp
  simp only [floorForm, Rat.cast_one, one_mul]
  rw [Real.cos_pi_div_two, f1]
  simp only [↓reduceIte]
  push_cast; ring

/-- `oddSign` on degrees 1 (both signs) and 2: an odd degree counts its leading sign, an even one nothing. -/
theorem oddSign_X : oddSign (Polynomial.X : ℝ[X]) = 1 := by
  simp [oddSign, Polynomial.natDegree_X]

theorem oddSign_neg_X : oddSign (-Polynomial.X : ℝ[X]) = -1 := by
  simp [oddSign, Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.leadingCoeff_neg]

theorem oddSign_X_sq : oddSign (Polynomial.X ^ 2 : ℝ[X]) = 0 := by
  simp [oddSign]

end Risch.Analytic.A6r.TestsA6d1b

#print axioms Risch.Analytic.A6r.TestsA6d1b.cos_floor
#print axioms Risch.Analytic.A6r.TestsA6d1b.cos_naive_jump
#print axioms Risch.Analytic.A6r.TestsA6d1b.cos_period
#print axioms Risch.Analytic.A6r.TestsA6d1b.cos_chart_value
#print axioms Risch.Analytic.A6r.TestsA6d1b.oddSign_X
#print axioms Risch.Analytic.A6r.TestsA6d1b.oddSign_neg_X
#print axioms Risch.Analytic.A6r.TestsA6d1b.oddSign_X_sq
