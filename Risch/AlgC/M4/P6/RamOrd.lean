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

/-- **The Hensel factorization at a ramified point.** For `P(y) = 0` with `P′(y) = t^{e−1}·u` (`u` a unit) and
`y − y_N = tᴺ·Z₀`, `N ≥ e`: `P(y_N + tᴺ Z) = t^{N+e−1}·Ft(Z)` with `Ft(Z₀) = 0` and `Ft′(Z₀(0)) = u(0)`. -/
theorem taylor_shift_div (P : (PowerSeries E)[X]) (y yN Z0 u : PowerSeries E) (N e : ℕ) (he : 1 ≤ e) (hNe : e ≤ N)
    (hy : y - yN = PowerSeries.X ^ N * Z0) (hP0 : P.eval y = 0)
    (hP1 : (derivative P).eval y = PowerSeries.X ^ (e - 1) * u) (hu : cc u ≠ 0) :
    ∃ Ft : (PowerSeries E)[X],
      P.comp (Polynomial.C yN + Polynomial.C (PowerSeries.X ^ N) * X) =
        Polynomial.C (PowerSeries.X ^ (N + e - 1)) * Ft ∧
      Ft.eval Z0 = 0 ∧ (Ft.map cc).derivative.eval (cc Z0) = cc u := by
  set M := N + e - 1 with hM
  set T := taylor y P with hT
  let q : ℕ → PowerSeries E := fun k =>
    if k = 0 then 0 else if k = 1 then u else T.coeff k * PowerSeries.X ^ (k * N - M)
  set Q' : (PowerSeries E)[X] := ∑ k ∈ Finset.range (P.natDegree + 1), monomial k (q k) with hQ'
  have hQ'c : ∀ k, Q'.coeff k = if k < P.natDegree + 1 then q k else 0 := by
    intro k
    rw [hQ', finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd (Finset.mem_range.2 hk) h), coeff_monomial, if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => by
        rw [coeff_monomial, if_neg]
        rintro rfl
        exact hk (Finset.mem_range.1 hb)
  -- `P(y + tᴺ W) = C(tᴹ)·Q'(W)`
  have hQ : T.comp (Polynomial.C (PowerSeries.X ^ N) * X) = Polynomial.C (PowerSeries.X ^ M) * Q' := by
    ext k : 1
    rw [comp_C_mul_X_coeff, coeff_C_mul, hQ'c]
    split_ifs with hk
    · simp only [q]
      split_ifs with h0 h1
      · subst h0; rw [hT, taylor_coeff_zero, hP0, zero_mul, mul_zero]
      · subst h1; rw [hT, taylor_coeff_one, hP1, pow_one, hM]
        rw [show N + e - 1 = (e - 1) + N by omega, pow_add]; ring
      · have hk2 : 2 ≤ k := by omega
        have hkM : M ≤ k * N := by
          have h1 : N + e - 1 ≤ 2 * N := by omega
          have h2 : 2 * N ≤ k * N := Nat.mul_le_mul_right N hk2
          omega
        rw [← pow_mul, mul_comm N k, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hkM]
    · rw [mul_zero]
      have : T.coeff k = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hT, natDegree_taylor]; omega
      rw [this, zero_mul]
  -- shift back by `Z₀`
  have hcomp : P.comp (Polynomial.C yN + Polynomial.C (PowerSeries.X ^ N) * X) =
      (T.comp (Polynomial.C (PowerSeries.X ^ N) * X)).comp (X - Polynomial.C Z0) := by
    rw [hT, taylor_apply, comp_assoc, comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp]
    have : yN = y - PowerSeries.X ^ N * Z0 := by rw [← hy]; ring
    rw [this, map_sub, map_mul]
    ring
  refine ⟨Q'.comp (X - Polynomial.C Z0), ?_, ?_, ?_⟩
  · rw [hcomp, hQ, mul_comp, C_comp]
  · rw [eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero, hQ'c, if_pos (by omega)]
    simp [q]
  · rw [Polynomial.map_comp, derivative_comp, eval_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, one_mul, eval_comp, eval_sub, eval_X,
      eval_C, sub_self, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map, hQ'c]
    have h1 : 1 < P.natDegree + 1 := by
      by_contra hc
      have hdeg : P.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C, eval_zero] at hP1
      rcases mul_eq_zero.1 hP1.symm with h | h
      · exact pow_ne_zero _ PowerSeries.X_ne_zero h
      · exact hu (by rw [h, map_zero])
    rw [if_pos (by omega)]
    simp [q]

end Risch.AlgC.M4.P6
