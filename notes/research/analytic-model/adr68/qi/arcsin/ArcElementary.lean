import ArcProofs
import ElemEx
set_option autoImplicit false
open Filter Topology
namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Analytic Risch.Analytic.AC1 Risch.Analytic.Adr70Elem

/-- The library's complex arcsin is the real one on `(−1, 1)`. -/
theorem asinF_real {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : asinF t = (Real.arcsin t : ℂ) := by
  have hp : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hc : sqF t = (Real.cos (Real.arcsin t) : ℂ) := by
    rw [sqF, h1, ← Complex.ofReal_log hp.le, Real.cos_arcsin, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; push_cast; rfl
  have hu : uF t = Complex.exp ((Real.arcsin t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_arcsin ht.1.le ht.2.le, uF, hc]; ring
  have b1 := Real.neg_pi_div_two_le_arcsin t
  have b2 := Real.arcsin_le_pi_div_two t
  rw [asinF, hu, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  linear_combination -(Real.arcsin t : ℂ) * Complex.I_mul_I

/-- **What "elementary" means for a formula with arcsin.** `arcsin(u)`, `u` rational and not constant near `x`,
`|u x| < 1`, has an analytic extension whose germ is elementary over `ℂ(z)` (algebraic, logarithm and exponential steps,
any complex constants): so AS-S2's "no elementary function" covers formulas containing `arcsin(u)`. -/
theorem elementary_arcsin {u : DExpr} (ru : RatY u = true) {x : ℝ} (hu : u.DefinedAt e0 x) (hux : |u.val e0 x| < 1)
    (hnc : ∃ᶠ t in 𝓝 x, u.val e0 t ≠ u.val e0 x) :
    ∃ (F : ℂ → ℂ) (h : AnalyticAt ℂ F x), IsElementaryGerm (x : ℂ) (mk (x : ℂ) F h.meromorphicAt) ∧
      ∀ᶠ t : ℝ in 𝓝 x, F t = ((DExpr.arcsin u).val e0 t : ℂ) := by
  obtain ⟨U, hU, rU, vU⟩ := ratY_ext u ru hu
  have hm : u.val e0 x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hux
  obtain ⟨ha, hel⟩ := elementaryOn_arcsin.1 _ hm
  obtain ⟨h, he⟩ := elementaryAt_comp (vU x) hU rU (fun hc => by
    have : ∀ᶠ t : ℝ in 𝓝 x, U t = U x := Complex.continuous_ofReal.continuousAt.eventually hc
    refine hnc (this.mono fun t ht => ?_)
    rw [vU, vU] at ht; simpa using ht) ha hel
  refine ⟨_, h, he, ?_⟩
  filter_upwards [(rat_cont ru hu).continuousAt.abs.eventually (gt_mem_nhds hux)] with t ht
  simp only [Function.comp, vU, DExpr.val]; exact asinF_real (abs_lt.1 ht)
#print axioms elementary_arcsin
end Risch.Analytic.ArcG0
