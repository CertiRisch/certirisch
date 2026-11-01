import Risch.Monomial.ResidueCriterion
import Risch.Examples.Gaussian

/-!
# `∫ 1/log x` is not elementary (ADR 0005, P5; signed off 2026-11-01, model form)

Over `C(x)(t)`, `t = log x` (`t′ = 1/x`), with `C` an algebraically closed field of constants:

* **`li_not_elementary`**: `1/t` has no antiderivative in any elementary extension, new
  constants allowed (`HasElementaryIntegralAnyConstants`, the plain meaning; by Phase 2's
  H7/H8 equivalence it is the same as `HasElementaryIntegral` here). By the residue criterion
  (`residue_criterion`, Bronstein Thm 5.6.1(ii)): `r = res_t(t, 1 − z·Dt) = 1 − z/x`, whose
  monic part `z − x` does not have constant coefficients.
* **Positive control** `loglog_elementary`: `(1/x)/t = (log t)′` has an elementary integral in
  the same field.

The realization form (every realization of the `log x` tower) waits for the invariance of
`HasElementaryIntegralAnyConstants` under differential `C`-isomorphisms (review P2–P3 I-4).
-/

namespace Risch

open Polynomial
open scoped Differential Risch

universe u

section Model

variable (C : Type u) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

/-- The constants of `C(x)` are `C`. -/
noncomputable def constantsEquivRatFunc : C ≃+* Constants (RatFunc C) :=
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

theorem constantsAlgClosed_ratFunc [IsAlgClosed C] : ConstantsAlgClosed (RatFunc C) :=
  IsAlgClosed.of_ringEquiv _ _ (constantsEquivRatFunc C)

/-- `log x` adds no constants: `1/x` is not a derivative in `C(x)`. -/
theorem logX_noNewConstants : ModelNoNewConstants (Polynomial.C (1 / RatFunc.X) : (RatFunc C)[X]) :=
  modelNoNewConstants_of_primitive _ fun v hv =>
    not_exists_deriv_eq_inv_X (K := C) ⟨v, by rw [hv, one_div]⟩

/-- `r = 1 − z/x` has a non-constant monic part `z − x`. -/
theorem not_monicConstCoeffs_li :
    ¬ MonicConstCoeffs (monoRTResultant (Polynomial.C (1 / RatFunc.X : RatFunc C)) (Polynomial.C 1) X) := by
  rw [monoRTResultant_C_X]
  intro h
  have hx : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
  have h0 := h 0
  have hlc : (Polynomial.C 1 - Polynomial.C (1 / RatFunc.X) * X : (RatFunc C)[X]).leadingCoeff =
      -(1 / RatFunc.X) := by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
  rw [hlc] at h0
  have : (Polynomial.C 1 - Polynomial.C (1 / RatFunc.X) * X : (RatFunc C)[X]).coeff 0 = 1 := by simp
  rw [this, show (1 : RatFunc C) / -(1 / RatFunc.X) = -RatFunc.X by field_simp,
    Derivation.map_neg, neg_eq_zero, deriv_X] at h0
  exact one_ne_zero h0

/-- `li_not_elementary` over any algebraically closed `C`. -/
theorem li_not_elementary_model [IsAlgClosed C] :
    ¬ HasElementaryIntegralAnyConstants
      (MonomialExt (RatFunc C) (Polynomial.C (1 / RatFunc.X))) (MonomialExt.t⁻¹) := by
  intro hint
  apply not_monicConstCoeffs_li C
  have hx : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
  have hd : IsNormalPoly (Polynomial.C (1 / RatFunc.X)) (X : (RatFunc C)[X]) := by
    refine ⟨0, Polynomial.C RatFunc.X, ?_⟩
    rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]
  have e : (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) 0 +
      algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C 1) /
        algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) X + 0 : RatFunc (RatFunc C)) =
      (MonomialExt.t : MonomialExt (RatFunc C) (Polynomial.C (1 / RatFunc.X)))⁻¹ := by
    rw [map_zero, C_1, map_one, RatFunc.algebraMap_X, zero_add, add_zero]
    exact one_div (RatFunc.X : RatFunc (RatFunc C))
  exact residue_criterion _ (logX_noNewConstants C) (constantsAlgClosed_ratFunc C) (p := 0) (h := 0) hd
    (by rw [C_1]; exact isCoprime_one_left) (by rw [degree_C one_ne_zero, degree_X]; exact zero_lt_one)
    (by simp [IsReducedElt, IsSpecialPoly]) (by rw [e]; exact hint)

/-- Positive control: `(1/x)/t = (log t)′` is elementary in the same field. -/
theorem loglog_elementary_model :
    HasElementaryIntegral (MonomialExt (RatFunc C) (Polynomial.C (1 / RatFunc.X)))
      (algebraMap (RatFunc C) _ (1 / RatFunc.X) / MonomialExt.t) := by
  refine hasElementaryIntegral_of_liouville ⟨Unit, inferInstance, fun _ => 1, fun _ => by simp,
    fun _ => MonomialExt.t, 0, ?_⟩
  rw [Fintype.sum_unique, one_mul, Derivation.map_zero, add_zero, Differential.logDeriv,
    MonomialExt.deriv_t_of_eq_C rfl]

end Model

/-- **`li` is not elementary** (signed off 2026-11-01, model form): `1/log x` has no
antiderivative in any elementary extension of `C(x)(log x)`, `C = AlgebraicClosure ℚ`, new
constants allowed. Statement-level `letI`, so no `Differential` instance is added. -/
theorem li_not_elementary :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ¬ HasElementaryIntegralAnyConstants
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (1 / RatFunc.X)))
      (MonomialExt.t⁻¹) :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  li_not_elementary_model (AlgebraicClosure ℚ)

/-- Positive control for `li_not_elementary`, in the same field: `∫ (1/x)/log x = log log x`. -/
theorem loglog_elementary :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    HasElementaryIntegral
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (1 / RatFunc.X)))
      (algebraMap (RatFunc (AlgebraicClosure ℚ)) _ (1 / RatFunc.X) / MonomialExt.t) :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  loglog_elementary_model (AlgebraicClosure ℚ)

end Risch
