import Risch

/-!
# Counterexample: the `a₀` half of Thm 5.9.1 needs `η₀ = b′`

The proposed `expPoly_a0` (`∫ p` elementary over `k(t)` iff `∫ a₀` elementary over `k`, for any
hyperexponential `t`, `Dt = η₀·t`) is false: over `k = C(x)(θ)`, `θ = e^{−x²}`, take `η₀ = θ`,
`s = ∅`, `a ≡ θ`. Then `p = θ = Dt/t`, so `∫ p = log t`, but `∫ e^{−x²}` is not elementary over
`k` (H6c). The log term `c·Dt/t = c·η₀` lands in the `t⁰` coefficient. Proved instead:
`expPoly_a0_of_eq_deriv` (the tower case `η₀ = b′`), `expPoly_a0'` (`a₀ − c·η₀`).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

section Counterexample

open scoped Risch

variable (C : Type) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

/-- The Gaussian `θ = e^{−x²}` is not the logarithmic derivative of a radical of `C(x)(θ)`. -/
theorem gauss_not_isLogDerivRadical :
    ¬ IsLogDerivRadical
      (MonomialExt.t : MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X)) := by
  rintro ⟨n, u, hn, hu, h⟩
  have hβ : ¬ IsLogDerivRadical (-2 * RatFunc.X : RatFunc C) := by
    rw [neg_two_X_eq]
    exact not_isLogDerivRadical_algebraMap_polynomial (mul_ne_zero (by simp) X_ne_zero)
  have hmnc := modelNoNewConstants_of_hyperexp _ hβ
  apply not_exists_deriv_add_mul_neg_two_X_eq_one (C := C)
  refine exists_eq_deriv_add_mul_of_hyperexp hmnc 1 (fun _ : Unit => ((n : RatFunc C))⁻¹)
    (fun _ => u) 0 ?_
  have hn' : ((n : RatFunc C)) ≠ 0 := Int.cast_ne_zero.mpr hn
  change ((n : RatFunc (RatFunc C))) * (RatFunc.X : RatFunc (RatFunc C)) = monomialDerivation
    (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (-2 * RatFunc.X) * X))
    (show RatFunc (RatFunc C) from u) / (show RatFunc (RatFunc C) from u) at h
  simp only [Finset.univ_unique, Finset.sum_singleton, map_zero, add_zero, map_one, one_mul,
    map_inv₀, map_intCast, ← h]
  field_simp

/-- With `η₀ = θ`, `s = ∅`, `a = θ`: `∫ p = ∫ θ·t⁰ = log t` is elementary over `k(t)`. -/
theorem gauss_lhs :
    HasElementaryIntegralAnyConstants
      (MonomialExt (MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))
        (Polynomial.C MonomialExt.t * X))
      (∑ i ∈ insert 0 (∅ : Finset ℤ),
        algebraMap (MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X)) _
          MonomialExt.t * MonomialExt.t ^ i) := by
  rw [insert_empty_eq, Finset.sum_singleton, zpow_zero, mul_one, ← logDeriv_t]
  refine (hasElemAny_sub_logDeriv _ 1 MonomialExt.t (Derivation.map_one_eq_zero _)
    RatFunc.X_ne_zero).mp ?_
  rw [one_mul, sub_self]
  exact (hasElementaryIntegral_of_eq_deriv (v := 0) (map_zero _)).anyConstants

end Counterexample

/-- **`expPoly_a0` as stated is false**: over `k = ℚ̄(x)(e^{−x²})` with `η₀ = e^{−x²}`, `s = ∅`,
`a ≡ η₀`, the left side holds (`∫ η₀ = log t`) and the right side fails (H6c). -/
theorem not_expPoly_a0 :
    ¬ ∀ (k : Type) [Field k] [CharZero k] [Differential k] (η₀ : k),
      ¬ IsLogDerivRadical η₀ → ConstantsAlgClosed k →
      ∀ (s : Finset ℤ) (a v : ℤ → k), (0 : ℤ) ∉ s →
      (∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) →
      (HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
        (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) ↔
      HasElementaryIntegralAnyConstants k (a 0)) := by
  intro H
  let _ : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  let _ : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  have := H (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
    MonomialExt.t (gauss_not_isLogDerivRadical _)
    (constantsAlgClosed_gaussianModel _) ∅ (fun _ => MonomialExt.t) (fun _ => 0) (by simp)
    (by simp)
  exact gaussian_not_elementary_model_anyConstants _ (this.mp (gauss_lhs _))


#print axioms not_expPoly_a0

end Risch.Exp
