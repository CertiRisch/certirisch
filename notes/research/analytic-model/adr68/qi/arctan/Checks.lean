import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
open Complex
#check @Complex.arctan
#check @Complex.ofReal_arctan
#check @Complex.log_mul
#check @Complex.log_inv
#check @Complex.arg_inv
#check @Complex.abs_arg_lt_pi_div_two_iff
#check @Complex.mem_slitPlane_iff
#check @analyticAt_clog
#check @AnalyticAt.clog
#check @Complex.log_conj
#check @Real.hasDerivAt_arctan
/-- The transfer identity the QI-L case needs: for real u,
`(i/2)·(log(1 − iu) − log(1 + iu)) = arctan u`. -/
example (u : ℝ) : (I / 2) * (log (1 - I * u) - log (1 + I * u)) = (Real.arctan u : ℂ) := by
  rw [ofReal_arctan, Complex.arctan]
  have hre1 : 0 < (1 + (u:ℂ) * I).re := by simp
  have hre2 : 0 < (1 - (u:ℂ) * I).re := by simp
  have h1 : (1 + (u:ℂ) * I) ≠ 0 := fun h => by simp [h] at hre1
  have h2 : (1 - (u:ℂ) * I) ≠ 0 := fun h => by simp [h] at hre2
  have a1 := (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre1))
  have a2 := (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre2))
  have hpi2 : (1 - (u:ℂ) * I).arg ≠ Real.pi := by
    intro h; rw [h] at a2; rw [abs_of_pos Real.pi_pos] at a2; linarith [Real.pi_pos]
  have hsplit : log ((1 + (u:ℂ) * I) / (1 - (u:ℂ) * I)) = log (1 + (u:ℂ) * I) - log (1 - (u:ℂ) * I) := by
    have harg : (1 + (u:ℂ) * I).arg + ((1 - (u:ℂ) * I)⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [arg_inv, if_neg hpi2]
      rw [abs_lt] at a1 a2
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, Real.pi_pos]
    rw [div_eq_mul_inv, log_mul h1 (inv_ne_zero h2) harg, log_inv _ hpi2]
    ring
  rw [hsplit, show (1 - I * (u:ℂ)) = 1 - (u:ℂ) * I by ring, show (1 + I * (u:ℂ)) = 1 + (u:ℂ) * I by ring]
  ring
