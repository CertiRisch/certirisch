import Risch

-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/KernelTests.lean`).
-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/NewtonMultiTests.lean`).

/-!
# Controls for linear Newton (`newton`)

`ω = 1 - t` (integral, `ω(0) = 1`), `F = t - t²/2` (`F' = ω`), `τ = 2`: `F(2) = 0 = F(0)`.
* `n2`: `p = 2`, `‖2‖ = 1/2 ≤ 1/p`: every hypothesis but `p ≠ 2` holds; the conclusion fails.
  This is the `p = 2`, `n = 2` failure (Coleman's `n(1, |2|) = 2`).
* `n3`: `p = 3`, `‖2‖ = 1 > 1/3`: every hypothesis but `‖τ‖ ≤ 1/p` holds (`τ` outside the
  disc); the conclusion fails.
-/

open Polynomial Risch.Jac.Padic

section

variable {p : ℕ} [Fact p.Prime]

lemma ev_coe (P : ℚ_[p][X]) (τ : ℚ_[p]) : ev (P : PowerSeries ℚ_[p]) τ = P.eval τ := by
  rw [ev, eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · simp [Polynomial.coeff_coe]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- `F = t - t²/2`. -/
noncomputable def Fc (p : ℕ) [Fact p.Prime] : ℚ_[p][X] := X - C (1 / 2) * X ^ 2

lemma Fc_deriv (h2 : (2 : ℚ_[p]) ≠ 0) :
    PowerSeries.derivative ((Fc p : ℚ_[p][X]) : PowerSeries ℚ_[p]) =
      ((1 - X : ℚ_[p][X]) : PowerSeries ℚ_[p]) := by
  rw [PowerSeries.derivative_coe, Fc]
  congr 1
  simp only [derivative_sub, derivative_X, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow]
  rw [show (C (1 / 2 : ℚ_[p])) * (C ((2 : ℕ) : ℚ_[p]) * X ^ (2 - 1)) = X by
    rw [← mul_assoc, ← C_mul]; push_cast; rw [one_div, inv_mul_cancel₀ h2, C_1, one_mul, pow_one]]

lemma Fc_ω (p : ℕ) [Fact p.Prime] :
    Integral ((1 - X : ℚ_[p][X]) : PowerSeries ℚ_[p]) ∧
      ‖PowerSeries.coeff 0 ((1 - X : ℚ_[p][X]) : PowerSeries ℚ_[p])‖ = 1 := by
  refine ⟨fun n => ?_, by simp [Polynomial.coeff_coe]⟩
  rw [Polynomial.coeff_coe, coeff_sub, coeff_one, coeff_X]
  rcases n with _ | _ | n <;> simp

lemma Fc_ev (h2 : (2 : ℚ_[p]) ≠ 0) :
    ev ((Fc p : ℚ_[p][X]) : PowerSeries ℚ_[p]) 2 = ev ((Fc p : ℚ_[p][X]) : PowerSeries ℚ_[p]) 0 := by
  rw [ev_coe, ev_coe, Fc]
  simp only [eval_sub, eval_X, eval_mul, eval_C, eval_pow]
  field_simp
  ring

end

/-- `n2`: at `p = 2` the conclusion fails; every other hypothesis holds. -/
lemma n2 : ‖(2 : ℚ_[2])‖ ≤ ((2 : ℕ) : ℝ)⁻¹ ∧ (2 : ℚ_[2]) ≠ 0 ∧
    ev ((Fc 2 : ℚ_[2][X]) : PowerSeries ℚ_[2]) 2 = ev ((Fc 2 : ℚ_[2][X]) : PowerSeries ℚ_[2]) 0 := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  refine ⟨?_, h2, Fc_ev h2⟩
  have := Padic.norm_p (p := 2)
  push_cast at this ⊢; rw [this]

/-- `n3`: at `p = 3` with `τ = 2` outside the disc the conclusion fails. -/
lemma n3 : ¬ ‖(2 : ℚ_[3])‖ ≤ ((3 : ℕ) : ℝ)⁻¹ ∧
    ev ((Fc 3 : ℚ_[3][X]) : PowerSeries ℚ_[3]) 2 = ev ((Fc 3 : ℚ_[3][X]) : PowerSeries ℚ_[3]) 0 := by
  refine ⟨?_, Fc_ev two_ne_zero⟩
  have h : ‖(2 : ℚ_[3])‖ = 1 := by
    have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3); push_cast at this; exact this
    have h4 : ‖(1 : ℚ_[3]) + 3‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h3, norm_one]; norm_num),
        h3, norm_one]; norm_num
    have hsq : ‖(2 : ℚ_[3])‖ ^ 2 = 1 := by
      rw [← norm_pow, show (2 : ℚ_[3]) ^ 2 = 1 + 3 by norm_num, h4]
    nlinarith [norm_nonneg (2 : ℚ_[3])]
  rw [h]; norm_num

#print axioms newton
#print axioms kernel_one_disc
#print axioms n2
#print axioms n3

/-!
# Control for `newton_multi`: distinct `x̄ᵢ` is needed

`p = 3`, `d = 2`, `x = (0, 0)` (the same `x̄`), `η = (1, -1)` (the branches `y` and `-y`: the
conjugate pair `Q, ιQ`), `ω_{0i} = ηᵢ`, `ω_{1i} = 0` (so `ω_{ji}(0) = xᵢ^j ηᵢ`), `F_{0i} = ηᵢ t`,
`F_{1i} = 0`, `τ = (3, 3) ≠ 0`. Every hypothesis holds except injectivity, and every `λ_j = 0`.
-/

open Polynomial Risch.Jac.Padic

noncomputable def ηc : Fin 2 → ℚ_[3] := ![1, -1]

noncomputable def Fc2 (j i : Fin 2) : PowerSeries ℚ_[3] :=
  if (j : ℕ) = 0 then ((C (ηc i) * X : ℚ_[3][X]) : PowerSeries ℚ_[3]) else 0

noncomputable def ωc2 (j i : Fin 2) : PowerSeries ℚ_[3] :=
  if (j : ℕ) = 0 then ((C (ηc i) : ℚ_[3][X]) : PowerSeries ℚ_[3]) else 0

lemma ηc_norm (i : Fin 2) : ‖ηc i‖ = 1 := by fin_cases i <;> simp [ηc]

lemma cmw_hyps :
    (∀ j i, Integral (ωc2 j i)) ∧
    (∀ j i, PowerSeries.derivative (Fc2 j i) = ωc2 j i) ∧
    (∀ j i, PowerSeries.coeff 0 (ωc2 j i) =
      (((![0, 0] : Fin 2 → ℤ_[3]) i : ℤ_[3]) : ℚ_[3]) ^ (j : ℕ) * ηc i) ∧
    (∀ i, ‖(![3, 3] : Fin 2 → ℚ_[3]) i‖ ≤ ((3 : ℕ) : ℝ)⁻¹) ∧
    (![3, 3] : Fin 2 → ℚ_[3]) ≠ 0 ∧
    ¬ Function.Injective fun i => (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) ((![0, 0] : Fin 2 → ℤ_[3]) i) := by
  have h3 : ‖(3 : ℚ_[3])‖ = ((3 : ℕ) : ℝ)⁻¹ := by
    have := Padic.norm_p (p := 3); push_cast at this ⊢; exact this
  refine ⟨fun j i => ?_, fun j i => ?_, fun j i => ?_, fun i => ?_, ?_, ?_⟩
  · intro n
    simp only [ωc2]
    split_ifs
    · rw [Polynomial.coeff_coe, coeff_C]; split_ifs <;> simp [ηc_norm]
    · simp
  · simp only [Fc2, ωc2]
    split_ifs
    · rw [PowerSeries.derivative_coe]; simp
    · simp
  · simp only [ωc2]
    split_ifs with h
    · rw [Polynomial.coeff_coe, coeff_C_zero, h, pow_zero, one_mul]
    · have : (j : ℕ) ≠ 0 := h
      simp only [Polynomial.coeff_coe, map_zero]
      rw [show ((![0, 0] : Fin 2 → ℤ_[3]) i) = 0 by fin_cases i <;> rfl, PadicInt.coe_zero,
        zero_pow this, zero_mul]
  · fin_cases i <;> simp [h3]
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := h (a₁ := 0) (a₂ := 1) (by simp); exact absurd this (by decide)

lemma cmw_zero (j : Fin 2) :
    ∑ i, (ev (Fc2 j i) ((![3, 3] : Fin 2 → ℚ_[3]) i) - ev (Fc2 j i) 0) = 0 := by
  simp only [Fc2]
  split_ifs
  · simp only [ev_coe, eval_mul, eval_C, eval_X, Fin.sum_univ_two, ηc]; simp
  · simp [ev]

#print axioms newton_multi
#print axioms vdm_iso
#print axioms kernel_multi
#print axioms residue_multi
#print axioms cmw_hyps
#print axioms cmw_zero
