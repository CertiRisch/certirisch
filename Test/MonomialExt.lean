import Risch.DifferentialAlgebra.MonomialExt

/-!
# Sanity tests for the model `MonomialExt K η` (ADR 0004, S2)

* the Gaussian model `ℚ(x)(t)`, `t′ = −2x·t`: `x′ = 1`, `t′ = −2x·t`, `t` is
  not a constant;
* the two-step tower `L₂ = ℚ(x)(t₁)(t₂)` with `t₁′ = 1/x`, `t₂′ = 1/(x·t₁)`:
  it is an algebra over `ℚ(x)` with the scalar tower, and `Algebra ℤ L₂` is
  `Ring.toIntAlgebra`;
* `Derivation.leibniz` rewrites on both (the `Algebra ℤ` diamond check);
* regression at `R = K`: standard `algebraMap` lemmas apply by `rw` and
  `simp` on the model.
-/

namespace Risch.MonomialExt.Test

open Polynomial
open scoped Differential Risch

/-- The Gaussian model over `ℚ(x)`. -/
abbrev G := MonomialExt (RatFunc ℚ) (Polynomial.C (-2 * RatFunc.X) * X)

noncomputable abbrev xG : G := algebraMap (RatFunc ℚ) G RatFunc.X

example : (xG)′ = 1 := by
  rw [deriv_algebraMap, deriv_X, map_one]

/-- `t′ = −2x·t`. -/
theorem gaussian_deriv_t :
    (MonomialExt.t : G)′ = algebraMap (RatFunc ℚ) G (-2 * RatFunc.X) * MonomialExt.t := by
  exact MonomialExt.deriv_t_of_eq_C_mul_X rfl

/-- Negative control: `t` is not a constant. -/
example : (MonomialExt.t : G)′ ≠ 0 := by
  rw [gaussian_deriv_t]
  refine mul_ne_zero ?_ ?_
  · rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
    exact mul_ne_zero (by norm_num) RatFunc.X_ne_zero
  · exact (MonomialExt.transcendental_t _).ne_zero

/-- `Derivation.leibniz` on the Gaussian model. -/
example (a b : G) : (a * b)′ = a * b′ + b * a′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

/-- `η₁ = 1/x`. Named, so that rewriting never reaches inside the type. -/
noncomputable def η₁ : (RatFunc ℚ)[X] := Polynomial.C (RatFunc.X⁻¹)

/-- `log x` over `ℚ(x)`. -/
abbrev L₁ := MonomialExt (RatFunc ℚ) η₁

/-- `η₂ = 1/(x·t₁)`. -/
noncomputable def η₂ : L₁[X] :=
  Polynomial.C (algebraMap (RatFunc ℚ) L₁ (RatFunc.X⁻¹) * (MonomialExt.t : L₁)⁻¹)

/-- `log log x` over `L₁`. -/
abbrev L₂ := MonomialExt L₁ η₂

example : IsScalarTower (RatFunc ℚ) L₁ L₂ := inferInstance

example : DifferentialAlgebra (RatFunc ℚ) L₂ := inferInstance

/-- `Algebra ℤ L₂` is the one `Differential` uses. -/
example : (inferInstance : Algebra ℤ L₂) = Ring.toIntAlgebra L₂ := by
  with_reducible_and_instances rfl

/-- `Derivation.leibniz` on `L₂`. -/
example (a b : L₂) : (a * b)′ = a * b′ + b * a′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

/-- `t₂′ = 1/(x·t₁)`, through the scalar tower. -/
example : (MonomialExt.t : L₂)′ =
    algebraMap (RatFunc ℚ) L₂ (RatFunc.X⁻¹) * (algebraMap L₁ L₂ MonomialExt.t)⁻¹ := by
  rw [MonomialExt.deriv_t_of_eq_C (η := η₂) rfl, map_mul, ← IsScalarTower.algebraMap_apply,
    map_inv₀ (algebraMap L₁ L₂)]

/-- Regression at `R = K`: `IsScalarTower.algebraMap_apply` by `rw` ... -/
example (c : RatFunc ℚ) :
    algebraMap (RatFunc ℚ) L₂ c = algebraMap L₁ L₂ (algebraMap (RatFunc ℚ) L₁ c) := by
  rw [IsScalarTower.algebraMap_apply (RatFunc ℚ) L₁ L₂]

/-- ... and by `simp`. -/
example (c : RatFunc ℚ) :
    algebraMap L₁ L₂ (algebraMap (RatFunc ℚ) L₁ c) = algebraMap (RatFunc ℚ) L₂ c := by
  simp [← IsScalarTower.algebraMap_apply]

/-- `Algebra.smul_def` at `R = K` on the model, by `rw` and `simp`. -/
example (c : RatFunc ℚ) (a : G) : c • a = algebraMap (RatFunc ℚ) G c * a := by
  rw [Algebra.smul_def]

example (c : RatFunc ℚ) (a : G) : c • a = algebraMap (RatFunc ℚ) G c * a := by
  simp [Algebra.smul_def]

end Risch.MonomialExt.Test
