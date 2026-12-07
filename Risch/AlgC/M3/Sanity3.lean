import Risch.AlgC.M3.RedModel3

/-!
# ADR 0060 stage S4: M3-S12a–b (the model's orders at the two points at infinity of `y² = x⁴ + 1`)

`infDatumK1 2 (X⁴ + 1)`: `g = 2`, `e = 1`, `d' = 2`; at `u = ±1` the branch is `x = s⁻¹`, `y = s⁻²·U` with
`U² = 1 + s⁴`, `U(0) = u` (`exists_root_ps_of`, over `ℚ`). So `x` has order `−1`, and `y − x² = s⁻²(U − 1)`
has order `2` at `u = 1` (`(U − 1)(U + 1) = s⁴`) and `−2` at `u = −1` (`U(0) − 1 = −2`).
-/

namespace Risch.AlgC.M3

open Polynomial

section X4

private lemma natDeg_x4 : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!

private lemma rev_x4 : revSer (X ^ 4 + 1 : ℚ[X]) 1 = 1 + PowerSeries.X ^ 4 := by
  have hr : (X ^ 4 + 1 : ℚ[X]).reverse = X ^ 4 + 1 := by
    rw [reverse, natDeg_x4]
    ext i
    rw [coeff_reflect]
    simp only [coeff_add, coeff_X_pow, coeff_one]
    rcases Nat.lt_or_ge i 5 with h | h
    · rw [revAt_le (by omega)]
      interval_cases i <;> simp
    · rw [revAt_eq_self_of_lt (by omega)]
  rw [revSer, hr, pow_one, comp_X]
  simp [add_comm]

/-- The branch data at `u = ±1`. -/
private lemma br_x4 (u : ℚ) (hu : u = 1 ∨ u = -1) :
    ((infDatumK1 2 (X ^ 4 + 1 : ℚ[X])).br u).1 = HahnSeries.single (-1 : ℤ) 1 ∧
    ((infDatumK1 2 (X ^ 4 + 1 : ℚ[X])).br u).2 = HahnSeries.single (-2 : ℤ) 1 *
      HahnSeries.ofPowerSeries ℤ ℚ (brInfK 2 (X ^ 4 + 1 : ℚ[X]) u) ∧
    (brInfK 2 (X ^ 4 + 1 : ℚ[X]) u) ^ 2 = 1 + PowerSeries.X ^ 4 ∧
    PowerSeries.constantCoeff (brInfK 2 (X ^ 4 + 1 : ℚ[X]) u) = u := by
  classical
  have hg : Nat.gcd 2 (X ^ 4 + 1 : ℚ[X]).natDegree = 2 := by rw [natDeg_x4]; rfl
  have hex : ∃ U : PowerSeries ℚ, U ^ 2 = revSer (X ^ 4 + 1 : ℚ[X]) (2 / Nat.gcd 2 (X ^ 4 + 1 : ℚ[X]).natDegree) ∧
      PowerSeries.constantCoeff U ^ (2 / Nat.gcd 2 (X ^ 4 + 1 : ℚ[X]).natDegree) = u := by
    rw [hg]
    obtain ⟨U, hU, hU0⟩ := exists_root_ps_of (n := 2) (by norm_num) (revSer (X ^ 4 + 1 : ℚ[X]) 1) u
      (by rw [rev_x4]; rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> norm_num)
    exact ⟨U, by simpa using hU, by simpa using hU0⟩
  have hbr : brInfK 2 (X ^ 4 + 1 : ℚ[X]) u = hex.choose := by unfold brInfK; rw [dif_pos hex]
  obtain ⟨hUn, hU0⟩ := hex.choose_spec
  obtain ⟨U, hUdef⟩ : ∃ U, U = hex.choose := ⟨_, rfl⟩
  rw [← hUdef] at hUn hU0 hbr
  rw [hg] at hUn hU0
  refine ⟨?_, ?_, ?_, ?_⟩
  · show HahnSeries.single (-((2 / Nat.gcd 2 (X ^ 4 + 1 : ℚ[X]).natDegree : ℕ) : ℤ)) 1 = _
    rw [hg]; rfl
  · show HahnSeries.single (-(((X ^ 4 + 1 : ℚ[X]).natDegree / Nat.gcd 2 (X ^ 4 + 1 : ℚ[X]).natDegree : ℕ) : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ ℚ (brInfK 2 (X ^ 4 + 1 : ℚ[X]) u) = _
    rw [hg, natDeg_x4]; rfl
  · rw [hbr, hUn]; norm_num [rev_x4]
  · rw [hbr]; simpa using hU0

/-- `Σ bₖ yᵏ` for `b = (b₀, b₁)` along a branch. -/
private lemma evalBr_two (b : Fin 2 → ℚ[X]) (B : LaurentSeries ℚ × LaurentSeries ℚ) :
    evalBr b B = (b 0).eval₂ (HahnSeries.C : ℚ →+* LaurentSeries ℚ) B.1 +
      (b 1).eval₂ (HahnSeries.C : ℚ →+* LaurentSeries ℚ) B.1 * B.2 := by
  rw [evalBr, Fin.sum_univ_two]; simp

end X4

/-- **M3-S12a.** On `y² = x⁴ + 1`, `x` has order `−1` at each of the two points at infinity (D-D1's
`ordK` at `none` gave `−2`: `ordK_x_inf_x4`). -/
theorem ordK3_x_inf_x4 (u : ℚ) (hu : u = 1 ∨ u = -1) :
    ordK3 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then X else 0) (.inr u) = ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨h1, -, -, -⟩ := br_x4 u hu
  show (evalBr _ ((infDatumK1 2 (X ^ 4 + 1 : ℚ[X])).br u)).orderTop = _
  rw [evalBr_two]
  simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, eval₂_X, eval₂_zero, zero_mul,
    add_zero]
  rw [h1, HahnSeries.orderTop_single one_ne_zero]

/-- **M3-S12b.** On `y² = x⁴ + 1`, `y − x²` has order `2` at `.inr 1` and `−2` at `.inr (−1)` (D-D1
gave `0` at `none`: `ordK_ysubx2_inf_x4`; the spike's orders `[2, −2]`, C4b). -/
theorem ordK3_ysubx2_inf_x4 :
    ordK3 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) (.inr 1) = ((2 : ℤ) : WithTop ℤ) ∧
    ordK3 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) (.inr (-1)) = ((-2 : ℤ) : WithTop ℤ) := by
  have key : ∀ u : ℚ, (u = 1 ∨ u = -1) →
      ordK3 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) (.inr u) =
        (HahnSeries.single (-2 : ℤ) (1 : ℚ) *
          HahnSeries.ofPowerSeries ℤ ℚ (brInfK 2 (X ^ 4 + 1 : ℚ[X]) u - 1)).orderTop := by
    intro u hu
    obtain ⟨h1, h2, -, -⟩ := br_x4 u hu
    show (evalBr _ ((infDatumK1 2 (X ^ 4 + 1 : ℚ[X])).br u)).orderTop = _
    rw [evalBr_two]
    simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, eval₂_neg, eval₂_X_pow, eval₂_one,
      one_mul]
    rw [h1, h2]
    congr 1
    rw [single_pow_one, map_sub, (HahnSeries.ofPowerSeries ℤ ℚ).map_one, mul_sub, mul_one]
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · rw [key 1 (Or.inl rfl)]
    obtain ⟨-, -, hU2, hU0⟩ := br_x4 1 (Or.inl rfl)
    set U := brInfK 2 (X ^ 4 + 1 : ℚ[X]) 1
    have hprod : HahnSeries.ofPowerSeries ℤ ℚ (U - 1) * HahnSeries.ofPowerSeries ℤ ℚ (U + 1) =
        HahnSeries.single (4 : ℤ) 1 := by
      rw [← map_mul, show (U - 1) * (U + 1) = U ^ 2 - 1 by ring, hU2, add_sub_cancel_left, map_pow,
        HahnSeries.ofPowerSeries_X, single_pow_one]; norm_num
    have hp1 : (HahnSeries.ofPowerSeries ℤ ℚ (U + 1)).orderTop = 0 :=
      orderTop_ofPS_unit (by rw [map_add, hU0, map_one]; norm_num)
    have hm := HahnSeries.orderTop_mul (HahnSeries.ofPowerSeries ℤ ℚ (U - 1)) (HahnSeries.ofPowerSeries ℤ ℚ (U + 1))
    rw [hprod, hp1, add_zero, HahnSeries.orderTop_single one_ne_zero] at hm
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, ← hm]
    norm_cast
  · rw [key (-1) (Or.inr rfl)]
    obtain ⟨-, -, -, hU0⟩ := br_x4 (-1) (Or.inr rfl)
    exact orderTop_single_mul_ofPS _ (by rw [map_sub, hU0, map_one]; norm_num)

end Risch.AlgC.M3
