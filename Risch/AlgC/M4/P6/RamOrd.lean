import Risch.AlgC.M4.P6.Ram
import Risch.AlgC.M4.Normality

/-!
# ADR 0062 P6 (§2.27, A): the order of `F_y` along a ramified branch

- `evalSerL_chain`: the chain rule `d/dt a(X(t), Y(t)) = a_x(X, Y)·X′ + a_y(X, Y)·Y′`;
- `order_Fy_branch`: along a branch with `F(X, Y) = 0`, `ord X′ = e − 1`, `Y′` a unit and `F_x(X(0), Y(0)) ≠ 0`,
  `F_y(X, Y)` has order exactly `e − 1`.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC

variable {E : Type} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))
local notation "dS" => (PowerSeries.derivative (R := E))

lemma dXL_X_pow (i : ℕ) : dXL ((X : E[X][X]) ^ i) = 0 := by
  rw [dXL, Finset.sum_eq_zero]
  intro j _
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma evalSerL_monomial (i : ℕ) (c : E[X]) (X0 Y0 : PowerSeries E) :
    evalSerL (monomial i c) X0 Y0 = c.eval₂ PowerSeries.C X0 * Y0 ^ i := by
  simp [evalSerL, ← C_mul_X_pow_eq_monomial]

lemma dS_eval₂ (c : E[X]) (X0 : PowerSeries E) :
    dS (c.eval₂ PowerSeries.C X0) = (derivative c).eval₂ PowerSeries.C X0 * dS X0 := by
  have h := Derivation.map_aeval (PowerSeries.derivative (R := E)) c X0
  simpa [aeval_def, smul_eq_mul] using h

/-- **The chain rule** for `a(X(t), Y(t))`. -/
theorem evalSerL_chain (a : E[X][X]) (X0 Y0 : PowerSeries E) :
    dS (evalSerL a X0 Y0) = evalSerL (dXL a) X0 Y0 * dS X0 + evalSerL (derivative a) X0 Y0 * dS Y0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evalSerL_add, map_add, hp, hq, Risch.AlgC.M4.dXL_add', derivative_add, evalSerL_add, evalSerL_add]
    ring
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, Risch.AlgC.M4.dXL_mul, Risch.AlgC.M4.dXL_C, dXL_X_pow, mul_zero, add_zero,
      C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, evalSerL_monomial, evalSerL_monomial, derivative_monomial,
      evalSerL_monomial, Derivation.leibniz, dS_eval₂, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases i with _ | i
    · simp
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_natCast]
      simp only [Nat.add_sub_cancel, map_natCast]
      push_cast
      ring

/-- **`F_y` along a branch has the order of `X′`** when `F_x` and `Y′` are units there. -/
theorem order_Fy_branch (F : E[X][X]) (X0 Y0 : PowerSeries E) (hF : evalSerL F X0 Y0 = 0)
    (hY' : cc (dS Y0) ≠ 0) (hFx : cc (evalSerL (dXL F) X0 Y0) ≠ 0) :
    (evalSerL (derivative F) X0 Y0).order = (dS X0).order := by
  have h := evalSerL_chain F X0 Y0
  rw [hF, map_zero] at h
  have h2 : evalSerL (derivative F) X0 Y0 * dS Y0 = -(evalSerL (dXL F) X0 Y0 * dS X0) := by
    linear_combination -h
  have e1 := congrArg PowerSeries.order h2
  rw [order_mul_unit _ _ hY', PowerSeries.order_neg, mul_comm, order_mul_unit _ _ hFx] at e1
  exact e1

end Risch.AlgC.M4.P6
