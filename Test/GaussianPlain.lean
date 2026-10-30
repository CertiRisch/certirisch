import Risch
import Mathlib.NumberTheory.Real.Irrational

/-!
# T15 controls (ADR 0004): H6c, the plain meaning

* H6c, `gaussian_not_elementary_algebraicClosure`;
* positive control in the same field: `−2x·t` has an antiderivative (`t`),
  so S8 is not false everywhere in the model;
* S9 holds for the model over `AlgebraicClosure ℚ`, and fails over `ℚ`
  (constants `ℚ`, `X² − 2`). So H7 does not apply over `ℚ`, and the
  hypothesis `IsAlgClosed C` of `gaussian_not_elementary_model_anyConstants`
  (through which H6c, itself hypothesis-free, is proved) is used.
-/

namespace Risch.GaussianPlain.Test

open Polynomial
open scoped Differential Risch

example :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ¬ HasElementaryIntegralAnyConstants
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
      MonomialExt.t :=
  gaussian_not_elementary_algebraicClosure

/-- Positive control: in the same field, `−2x·t = t′` has an antiderivative. -/
example :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    HasElementaryIntegralAnyConstants
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
      (algebraMap (RatFunc (AlgebraicClosure ℚ)) _ (-2 * RatFunc.X) * MonomialExt.t) :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  (hasElementaryIntegral_of_eq_deriv (MonomialExt.deriv_t_of_eq_C_mul_X rfl)).anyConstants

/-- S9 for the model over `AlgebraicClosure ℚ`. -/
example :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ConstantsAlgClosed
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X)) :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  constantsAlgClosed_gaussianModel (AlgebraicClosure ℚ)

/-- Negative: over `ℚ` the model's constants are `ℚ`, not algebraically closed. -/
example : ¬ ConstantsAlgClosed (MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X)) := by
  intro h
  have : IsAlgClosed (Constants (MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X))) := h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 - C 2 :
    (Constants (MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X)))[X])
    (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨q, hq⟩ := gaussianModel_mem_range_of_deriv_eq_zero ℚ r.2
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  have hr' := congrArg Subtype.val hr
  simp only [SubmonoidClass.coe_pow] at hr'
  -- any ring hom `ℚ → E` (avoids the accepted `Algebra ℚ` diamond on the model)
  have key : ∀ ψ : ℚ →+* MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X),
      ψ q = ↑r → q ^ 2 = 2 := fun ψ h => ψ.injective (by
    rw [map_pow, map_ofNat, h]
    rw [hr']; rfl)
  have hq2 := key _ hq
  have hq2' : (q : ℝ) ^ 2 = 2 := by exact_mod_cast hq2
  have hs : Real.sqrt 2 = |(q : ℝ)| := by rw [← hq2', Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|q|, by push_cast; rw [hs]⟩

end Risch.GaussianPlain.Test
