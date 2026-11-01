import Risch

/-!
# Tests for the residue criterion and Rothstein–Trager in `k(t)` (ADR 0005, P5)

* S24 sanity tests (signed off 2026-11-01): `r = res_t(d, a − z·Dd)` for `d = t`.
* `r ≠ 0` (the lead's condition): `MonicConstCoeffs 0` holds trivially, `monoRTResultant_ne_zero`
  excludes it for coprime `a, d`, and **without coprimality `r = 0` does occur** (control).
* **`∫ 1/log x` is not elementary over `Q̄(x)`** (Liouville's `li`), by the residue criterion:
  `r = 1 − z/x` has the non-constant monic part `z − x`.
* Positive: `∫ (1/x)/log x` passes the criterion; Rothstein–Trager applies to `∫ 1/t` over a
  field of constants.
-/

namespace Risch.ResidueCriterionTest

open Risch Polynomial
open scoped Differential Risch

/-- For `d = t` and `Dt = c ∈ k`: `r = a₀ − c·z`. -/
theorem rt_deg_one {k : Type*} [Field k] [Differential k] (a0 c : k) :
    monoRTResultant (C c) (C a0) X = C a0 - C c * X := by
  have e : ((C a0 : k[X]).map C - C X * ((Differential.implicitDeriv (C c)) X).map C : k[X][X]) =
      C (C a0 - C c * X) := by
    rw [Differential.implicitDeriv_X, Polynomial.map_C, Polynomial.map_C, ← C_mul, ← C_sub,
      mul_comm]
  rw [monoRTResultant, e, natDegree_C, resultant_zero_right_deg, natDegree_X, coeff_C_zero, pow_one]

/-! ## S24 over `ℚ` and `ℚ(x)` -/

/-- `t = x` over `ℚ`, `∫ 1/t`: `r = 1 − z`, monic part `z − 1` (positive). -/
example : MonicConstCoeffs (k := ℚ) (monoRTResultant (C 1) (C 1) X) := by
  rw [rt_deg_one]; intro i; exact rat_deriv_eq_zero _

/-! ## `r ≠ 0` -/

/-- The definition alone is vacuous at `r = 0` ... -/
example : MonicConstCoeffs (0 : ℚ[X]) := monicConstCoeffs_zero

/-- ... and `r ≠ 0` for coprime `a, d` excludes that case. -/
example : monoRTResultant (k := ℚ) (C 1) (C 1) X ≠ 0 :=
  monoRTResultant_ne_zero _ (by simpa using (isCoprime_one_left : IsCoprime (1 : ℚ[X]) X))

/-- Control: without coprimality, `r = 0` occurs (`a = d = t`, `Dt = 0`). -/
example : monoRTResultant (k := ℚ) 0 X X = 0 := by
  have e : ((X : ℚ[X]).map C - C X * ((Differential.implicitDeriv (0 : ℚ[X])) X).map C : ℚ[X][X]) =
      X := by
    rw [Differential.implicitDeriv_X]; simp
  rw [monoRTResultant, e, Polynomial.map_X]
  have := resultant_self_eq_zero (X : ℚ[X][X]) (by simp)
  rw [natDegree_X] at this ⊢
  rw [natDegree_X]
  exact this

/-! ## `log x` over `Q̄(x)` -/

section Log

abbrev Q := AlgebraicClosure ℚ

/-- `C ≃ Const(C(x))` for a field of constants `C`. -/
noncomputable def constantsEquiv (C : Type) [Field C] [CharZero C] [Differential C]
    [Fact (∀ c : C, c′ = 0)] : C ≃+* Constants (RatFunc C) :=
  RingEquiv.ofBijective
    ((algebraMap C (RatFunc C)).codRestrict (Constants (RatFunc C)) fun c => by
      rw [mem_constants_iff, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
        ratFunc_deriv_eq_monomialDerivation,
        monomialDerivation_algebraMap_polynomial]
      simp [(Fact.out : ∀ c : C, c′ = 0)])
    ⟨fun a b h => (FaithfulSMul.algebraMap_injective C (RatFunc C)) (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨c, rfl⟩ := modelNoNewConstants_of_primitive 1
          (fun v hv => one_ne_zero (hv.symm.trans ((Fact.out : ∀ c : C, c′ = 0) v))) y
          (by rw [← ratFunc_deriv_eq_monomialDerivation]; exact hy)
        exact ⟨c, rfl⟩⟩

variable [Differential Q] [Fact (∀ c : Q, c′ = 0)]

noncomputable def x : RatFunc Q := RatFunc.X

theorem hC : ConstantsAlgClosed (RatFunc Q) := IsAlgClosed.of_ringEquiv _ _ (constantsEquiv Q)

/-- `log x` adds no constants: `1/x` is not a derivative in `Q̄(x)`. -/
theorem hnc : ModelNoNewConstants (C (1 / x) : (RatFunc Q)[X]) :=
  modelNoNewConstants_of_primitive _ fun v hv =>
    not_exists_deriv_eq_inv_X (K := Q) ⟨v, by rw [hv, x, one_div]⟩

theorem t_normal : IsNormalPoly (C (1 / x)) (X : (RatFunc Q)[X]) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  refine ⟨0, C x, ?_⟩
  rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]

omit [Differential Q] [Fact (∀ c : Q, c′ = 0)] in
theorem t_coprime : IsCoprime (C 1 : (RatFunc Q)[X]) X := by
  rw [C_1]; exact isCoprime_one_left

omit [Differential Q] [Fact (∀ c : Q, c′ = 0)] in
theorem t_deg : (C 1 : (RatFunc Q)[X]).degree < (X : (RatFunc Q)[X]).degree := by
  rw [degree_C one_ne_zero, degree_X]; exact zero_lt_one

theorem zero_reduced (η : (RatFunc Q)[X]) : IsReducedElt η 0 := by
  simp [IsReducedElt, IsSpecialPoly]

/-- `∫ 1/log x`: `r = 1 − z/x`, whose monic part `z − x` is not constant. -/
theorem not_monicConstCoeffs_li : ¬ MonicConstCoeffs (monoRTResultant (C (1 / x)) (C 1) X) := by
  rw [rt_deg_one]
  intro h
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h0 := h 0
  have hlc : (C 1 - C (1 / x) * X : (RatFunc Q)[X]).leadingCoeff = -(1 / x) := by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
  rw [hlc] at h0
  have : (C 1 - C (1 / x) * X : (RatFunc Q)[X]).coeff 0 = 1 := by simp
  rw [this, show (1 : RatFunc Q) / -(1 / x) = -x by field_simp] at h0
  rw [Derivation.map_neg, neg_eq_zero] at h0
  have hX : x′ = 1 := deriv_X
  rw [hX] at h0
  exact one_ne_zero h0

/-- **`∫ 1/log x` is not elementary over `Q̄(x)`** (`li`, Liouville 1835), by the residue
criterion with algebraically closed constants. A candidate headline example (`Examples/`, to be
proposed for sign-off). -/
theorem li_not_elementary :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt (RatFunc Q) (C (1 / x)))
      ((RatFunc.X : RatFunc (RatFunc Q))⁻¹ : RatFunc (RatFunc Q)) := by
  intro hint
  apply not_monicConstCoeffs_li
  have e : (algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) 0 +
      algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) (C 1) /
        algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) X + 0 : RatFunc (RatFunc Q)) =
      (RatFunc.X : RatFunc (RatFunc Q))⁻¹ := by
    rw [map_zero, C_1, map_one, RatFunc.algebraMap_X, zero_add, add_zero]
    exact one_div (RatFunc.X : RatFunc (RatFunc Q))
  exact residue_criterion (C (1 / x)) hnc hC (p := 0) t_normal t_coprime t_deg
    (zero_reduced _) (by rw [e]; exact hint)

/-- Positive: `∫ (1/x)/log x = log log x` passes the criterion (`r = (1 − z)/x`). -/
example : MonicConstCoeffs (monoRTResultant (C (1 / x)) (C (1 / x)) X) := by
  rw [rt_deg_one]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hlc : (C (1 / x) - C (1 / x) * X : (RatFunc Q)[X]).leadingCoeff = -(1 / x) := by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
  intro i
  rw [hlc]
  rcases i with _ | _ | i
  · simp only [coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero]
    rw [show (1 / x) / -(1 / x) = (-1 : RatFunc Q) by field_simp]
    simp
  · simp only [coeff_sub, coeff_C_succ, coeff_C_mul, zero_add, coeff_X_one, mul_one, zero_sub]
    rw [show -(1 / x) / -(1 / x) = (1 : RatFunc Q) by field_simp]
    simp
  · simp

/-- Rothstein–Trager instance: `∫ (1/x)/t` over `Q̄(x)(log x)` is `log t` plus a polynomial. -/
example : ∃ cs : List (RatFunc Q × (RatFunc Q)[X]), (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧
      cu.2 ∣ X ∧ cu.2 ∣ C (1 / x) - C cu.1 * (Differential.implicitDeriv (C (1 / x))) X ∧
      ∀ w, w ∣ X → w ∣ C (1 / x) - C cu.1 * (Differential.implicitDeriv (C (1 / x))) X →
        w ∣ cu.2) ∧
    algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) (C (1 / x)) /
        algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) X -
      (cs.map fun cu => RatFunc.C cu.1 * (monomialDerivation
        (algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) (C (1 / x)))
        (algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) cu.2) /
          algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q)) cu.2)).sum ∈
      (algebraMap (RatFunc Q)[X] (RatFunc (RatFunc Q))).range := by
  refine rothsteinTrager_monomial (C (1 / x)) hC t_normal ?_ ?_ ?_
  · have hx : x ≠ 0 := RatFunc.X_ne_zero
    refine ⟨C x, 0, ?_⟩
    rw [zero_mul, add_zero, ← C_mul, mul_one_div_cancel hx, C_1]
  · have hx : x ≠ 0 := RatFunc.X_ne_zero
    rw [degree_C (one_div_ne_zero hx), degree_X]; exact zero_lt_one
  · rw [rt_deg_one]
    have hx : x ≠ 0 := RatFunc.X_ne_zero
    have hlc : (C (1 / x) - C (1 / x) * X : (RatFunc Q)[X]).leadingCoeff = -(1 / x) := by
      rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
    intro i
    rw [hlc]
    rcases i with _ | _ | i
    · simp only [coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero]
      rw [show (1 / x) / -(1 / x) = (-1 : RatFunc Q) by field_simp]
      simp
    · simp only [coeff_sub, coeff_C_succ, coeff_C_mul, zero_add, coeff_X_one, mul_one, zero_sub]
      rw [show -(1 / x) / -(1 / x) = (1 : RatFunc Q) by field_simp]
      simp
    · simp

end Log

/-! The signed-off `Examples/` theorems (model form), instantiated. -/
example : True := by have := @li_not_elementary; trivial
example : True := by have := @loglog_elementary; trivial

end Risch.ResidueCriterionTest
