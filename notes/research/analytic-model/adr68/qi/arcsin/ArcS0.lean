import Mathlib
set_option autoImplicit false
namespace Risch.Analytic.ArcG0
theorem arcsin_eq_two_arctan {v : ℝ} (hv : |v| < 1) :
    Real.arcsin v = 2 * Real.arctan (v / (1 + Real.sqrt (1 - v ^ 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have ha : Real.arcsin v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.2 h1, Real.arcsin_lt_pi_div_two.2 h2⟩
  have hs : v = Real.sin (2 * (Real.arcsin v / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arcsin h1.le h2.le]
  have hc : Real.sqrt (1 - v ^ 2) = Real.cos (2 * (Real.arcsin v / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arcsin]
  have hp : 0 < Real.cos (Real.arcsin v / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
  have ht : v / (1 + Real.sqrt (1 - v ^ 2)) = Real.tan (Real.arcsin v / 2) := by
    rw [hc]; nth_rewrite 1 [hs]
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [ht, Real.arctan_tan (by linarith [ha.1, Real.pi_pos]) (by linarith [ha.2, Real.pi_pos])]; ring

theorem arccos_eq_two_arctan {v : ℝ} (hv : |v| < 1) :
    Real.arccos v = 2 * Real.arctan (Real.sqrt (1 - v ^ 2) / (1 + v)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have h0 : 0 < Real.arccos v := Real.arccos_pos.2 h2
  have hpi : Real.arccos v < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi v) fun h => by
    linarith [Real.arccos_eq_pi.1 h]
  have hc : v = Real.cos (2 * (Real.arccos v / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos h1.le h2.le]
  have hs : Real.sqrt (1 - v ^ 2) = Real.sin (2 * (Real.arccos v / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arccos]
  have hp : 0 < Real.cos (Real.arccos v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : Real.sqrt (1 - v ^ 2) / (1 + v) = Real.tan (Real.arccos v / 2) := by
    rw [hs]; conv_lhs => rw [show (1 : ℝ) + v = 1 + Real.cos (2 * (Real.arccos v / 2)) by rw [← hc]]
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [ht, Real.arctan_tan (by linarith) (by linarith)]; ring

#print axioms arcsin_eq_two_arctan
#print axioms arccos_eq_two_arctan

end Risch.Analytic.ArcG0
