import Risch.AlgC.M4.TopDefs

/-! Sanity tests for §2.17's definitions (rule: tests that fail if a definition is vacuous or trivial). -/

open Polynomial Risch.AlgC.M4

namespace Adr62TopTests

/-- The Fermat cubic `y³ + x³ + 1` (outer variable `y`). -/
noncomputable def fermat : ℚ[X][X] := X ^ 3 + C (X ^ 3 + 1)
/-- Three concurrent lines `y³ − x³` (singular at the origin). -/
noncomputable def lines3 : ℚ[X][X] := X ^ 3 - C (X ^ 3)

-- holoIdxP: g = (n−1)(n−2)/2 monomials xⁱyʲ, i + j ≤ n − 3
example : holoIdxP 3 = [(0, 0)] := by decide
example : holoIdxP 4 = [(0, 0), (0, 1), (1, 0)] := by decide
example : (holoIdxP 5).length = 6 := by decide

theorem evalAt_fermat (ξ η : ℚ) : evalAt fermat ξ η = η ^ 3 + ξ ^ 3 + 1 := by
  simp [evalAt, fermat]; ring

theorem evalAt_lines3 (ξ η : ℚ) : evalAt lines3 ξ η = η ^ 3 - ξ ^ 3 := by
  simp [evalAt, lines3]

/-- `F_n(1, Y)` of the Fermat cubic is `Y³ + 1`. -/
theorem topF_fermat : topF 3 fermat = X ^ 3 + 1 := by
  simp only [topF, fermat, Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_X_pow, coeff_C]
  norm_num
  rw [← C_mul_X_pow_eq_monomial]; simp [coeff_one]; ring

theorem coeff_dXL (F : ℚ[X][X]) (i : ℕ) : (dXL F).coeff i = derivative (F.coeff i) := by
  classical
  simp only [dXL, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem dXL_lines3 : dXL lines3 = -C (3 * X ^ 2) := by
  ext1 i
  rw [coeff_dXL]
  simp only [lines3, coeff_sub, coeff_X_pow, coeff_C, coeff_neg]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
    rw [show (1 : ℚ[X]) = C 1 from C_1.symm, ← C_add]; norm_num; exact map_ofNat C 3
  · simp [hi.ne']
    split_ifs <;> simp

/-- Negative: three concurrent lines are not smooth (the origin). -/
theorem not_smoothProjP_lines3 : ¬ SmoothProjP 3 lines3 := by
  intro h
  rcases h.1 0 0 (by rw [evalAt_lines3]; norm_num) with h' | h'
  · apply h'; rw [dXL_lines3]; simp [evalAt]
  · apply h'; rw [lines3, derivative_sub, derivative_X_pow, derivative_C]; simp [evalAt]

theorem dXL_fermat : dXL fermat = C (3 * X ^ 2) := by
  ext1 i
  rw [coeff_dXL]
  simp only [fermat, coeff_add, coeff_X_pow, coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
    rw [show (1 : ℚ[X]) = C 1 from C_1.symm, ← C_add]; norm_num; exact map_ofNat C 3
  · simp [hi.ne']
    split_ifs <;> simp

/-- Positive: the Fermat cubic is smooth, affinely and at infinity. -/
theorem smoothProjP_fermat : SmoothProjP 3 fermat := by
  refine ⟨fun ξ η h => ?_, fun β hβ => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [dXL_fermat] at h1
    rw [fermat, derivative_add, derivative_X_pow, derivative_C] at h2
    simp [evalAt] at h1 h2
    rw [evalAt_fermat, h1, h2] at h
    norm_num at h
  · left
    rw [topF_fermat] at hβ ⊢
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hβ
    have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ
    simp [hβ0]; norm_num

end Adr62TopTests
