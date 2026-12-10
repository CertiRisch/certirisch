import Risch.AlgC.M4.P6.Ord

/-!
# ADR 0062 P6 (§2.27, A): normalizing a ramified branch, over any field of characteristic `0`

At a smooth point where `F_y = 0`, P6's x-branch has `X(s) − α = τ(s)` of order `e` (`ordAff_xsub`). For the place
witness `x = α + c·tᵉ`:
- `exists_root_one`: a unit series with constant term `1` has an `e`-th root with constant term `1` (Hensel; no
  algebraic closure needed, unlike Lemma 6′'s `exists_pow_root`, because the constant `c₀` is kept in the witness);
- `exists_lambda_c`: `τ = c₀·λᵉ` with `λ` of order exactly `1` (`coeff 1 λ = 1`) and `c₀ ≠ 0`;
- **`normalize_branch`**: with `σ = λ⁻¹` (Mathlib's `substInvOfIsUnit`), `τ(σ(t)) = c₀·tᵉ`.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

variable {E : Type*} [Field E] [CharZero E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- A unit series with constant term `1` has an `e`-th root with constant term `1`. -/
theorem exists_root_one (c : PowerSeries E) (hc : cc c = 1) (e : ℕ) (he : 0 < e) :
    ∃ γ : PowerSeries E, γ ^ e = c ∧ cc γ = 1 := by
  obtain ⟨γ, hγ, hγ0⟩ := PowerSeries.exists_root_hensel (X ^ e - Polynomial.C c) 1
    (by simp [hc]) (by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hc,
        derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        mul_one]
      exact_mod_cast he.ne')
  refine ⟨γ, ?_, hγ0⟩
  have := hγ.eq_zero
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
  exact this

/-- `τ` of order `e ≥ 1` is `c₀·λᵉ` with `λ` of order `1`, `coeff 1 λ = 1`, `c₀ ≠ 0`. -/
theorem exists_lambda_c (τ : PowerSeries E) (e : ℕ) (he : 0 < e) (hτ : τ.order = e) :
    ∃ (lam : PowerSeries E) (c₀ : E), PowerSeries.C c₀ * lam ^ e = τ ∧ cc lam = 0 ∧
      PowerSeries.coeff 1 lam = 1 ∧ c₀ ≠ 0 := by
  have htn : τ.order.toNat = e := by rw [hτ]; rfl
  set d := τ.divXPowOrder with hd
  have hd0 : cc d ≠ 0 := by
    rw [hd, PowerSeries.constantCoeff_divXPowOrder, htn]
    exact (PowerSeries.order_eq_nat.1 hτ).1
  set c₀ := cc d
  obtain ⟨γ, hγ, hγ0⟩ := exists_root_one (PowerSeries.C c₀⁻¹ * d) (by
    rw [map_mul, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hd0]) e he
  refine ⟨PowerSeries.X * γ, c₀, ?_, by simp, ?_, hd0⟩
  · rw [mul_pow, hγ, ← mul_assoc, mul_comm (PowerSeries.C c₀), mul_assoc, ← mul_assoc (PowerSeries.C c₀),
      ← map_mul, mul_inv_cancel₀ hd0, map_one, one_mul, ← htn, PowerSeries.X_pow_order_mul_divXPowOrder]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ0]

/-- **Normalizing a ramified branch**: `τ(σ(t)) = c₀·tᵉ` for a substitution `σ` of order exactly `1`. -/
theorem normalize_branch (τ : PowerSeries E) (e : ℕ) (he : 0 < e) (hτ : τ.order = e) :
    ∃ (σ : PowerSeries E) (c₀ : E), cc σ = 0 ∧ PowerSeries.coeff 1 σ ≠ 0 ∧ c₀ ≠ 0 ∧
      PowerSeries.subst σ τ = PowerSeries.C c₀ * PowerSeries.X ^ e := by
  obtain ⟨lam, c₀, hlam, hl0, hl1, hc₀⟩ := exists_lambda_c τ e he hτ
  have hu : IsUnit (PowerSeries.coeff 1 lam) := by rw [hl1]; exact isUnit_one
  set σ := lam.substInvOfIsUnit hu
  have hσ : PowerSeries.HasSubst σ := PowerSeries.HasSubst.substInvOfIsUnit lam hu
  refine ⟨σ, c₀, PowerSeries.constantCoeff_substInvOfIsUnit lam hu, ?_, hc₀, ?_⟩
  · rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.ne_zero _
  · rw [← hlam, ← PowerSeries.coe_substAlgHom hσ, map_mul, map_pow, PowerSeries.coe_substAlgHom hσ,
      PowerSeries.subst_C, PowerSeries.subst_substInvOfIsUnit_right lam hl0 hu]
    rfl

end Risch.AlgC.M4.P6
