import Risch.DifferentialAlgebra.MonomialEquiv

/-!
# Sanity tests for H1 and the `IsLiouville` transfer (ADR 0004, T3)
-/

namespace Risch.MonomialEquiv.Test

open Polynomial
open scoped Differential Risch

noncomputable def ηG : (RatFunc ℚ)[X] := Polynomial.C (-2 * RatFunc.X) * X

/-- The Gaussian model over `ℚ(x)`. -/
abbrev G := MonomialExt (RatFunc ℚ) ηG

/-- H1 applies to the model itself (its hypotheses are satisfiable). -/
example : ∃ e : MonomialExt (RatFunc ℚ) ηG ≃ₐ[RatFunc ℚ] G,
    e MonomialExt.t = MonomialExt.t ∧ ∀ x, e x′ = (e x)′ :=
  exists_monomialExt_equiv _ (MonomialExt.transcendental_t _) (MonomialExt.adjoin_t _)
    (MonomialExt.deriv_t _)

lemma gaussian_t_ne_zero : (MonomialExt.t : G)′ ≠ 0 := by
  rw [MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl]
  refine mul_ne_zero ?_ (MonomialExt.transcendental_t _).ne_zero
  rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
  exact mul_ne_zero (by norm_num) RatFunc.X_ne_zero

/-- Negative control: the Gaussian field is not the model with `t′ = 0`
(no isomorphism matching `t` commutes with the derivations). -/
example : ¬ ∃ e : MonomialExt (RatFunc ℚ) 0 ≃ₐ[RatFunc ℚ] G,
    e MonomialExt.t = MonomialExt.t ∧ ∀ x, e x′ = (e x)′ := by
  rintro ⟨e, het, he⟩
  have h := he MonomialExt.t
  rw [MonomialExt.deriv_t_of_eq_C (a := 0) (by simp), map_zero, map_zero, het] at h
  exact gaussian_t_ne_zero h.symm

/-- The transfer, along the isomorphism given by H1. -/
example [IsLiouville (RatFunc ℚ) (MonomialExt (RatFunc ℚ) ηG)] : IsLiouville (RatFunc ℚ) G := by
  obtain ⟨e, -, he⟩ := exists_monomialExt_equiv (η := ηG) (MonomialExt.t : G)
    (MonomialExt.transcendental_t _) (MonomialExt.adjoin_t _) (MonomialExt.deriv_t _)
  exact isLiouville_of_algEquiv e he

end Risch.MonomialEquiv.Test
