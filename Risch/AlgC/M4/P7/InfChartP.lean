import Risch.AlgC.M4.P7.SwapP
import Risch.AlgC.M4.P6.InfLink

/-!
# ADR 0062 P7 (A3, step 7): the chart at infinity, along series

`evalSerL_Fst`: for a unit `S` of `E⟦s⟧` and `deg B_j + j ≤ M`,
`B*(S, W) = S^M · B(S⁻¹, W·S⁻¹)` with `B* = Fst M B` (the reflection `s^M·B(1/s, w/s)`).

`ordAff_chart`: over `𝕂`, at an affine point `(ξ, η)` of `F = 0` with `ξ ≠ 0`, the order of `B` is the order of
`B* = Fst M B` on `F* = Fst n F` at `(ξ⁻¹, η·ξ⁻¹)`: the parametrization `(S, W)` of `F*` there gives the
parametrization `(S⁻¹, W·S⁻¹)` of `F`, and `ordAff_eq_par`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

section Gen

variable {E : Type} [Field E]

lemma evalSerL_monomial (j : ℕ) (q : E[X]) (A B : PowerSeries E) :
    evalSerL (monomial j q) A B = q.eval₂ PowerSeries.C A * B ^ j := by
  rw [evalSerL, Polynomial.map_monomial, eval_monomial]; rfl

/-- **Reflection along series.** -/
theorem evalSerL_Fst (M : ℕ) (B : E[X][X]) (hB : ∀ j, B.coeff j ≠ 0 → (B.coeff j).natDegree + j ≤ M)
    (S W : PowerSeries E) [Invertible S] :
    evalSerL (Fst M B) S W = S ^ M * evalSerL B (⅟S) (W * ⅟S) := by
  have hdeg : B.natDegree < M + 1 := by
    by_cases h0 : B = 0
    · rw [h0, natDegree_zero]; omega
    · have := hB _ (leadingCoeff_ne_zero.2 h0); omega
  have hR : evalSerL B (⅟S) (W * ⅟S) =
      ∑ j ∈ Finset.range (M + 1), (B.coeff j).eval₂ PowerSeries.C (⅟S) * (W * ⅟S) ^ j := by
    rw [evalSerL, eval_eq_sum_range' (n := M + 1) (lt_of_le_of_lt natDegree_map_le hdeg)]
    simp only [coeff_map, coe_eval₂RingHom]
  rw [Fst, evalSerL_eq, map_sum, hR, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ M := by have := Finset.mem_range.1 hj; omega
    rw [← evalSerL_eq, evalSerL_monomial]
    by_cases h0 : B.coeff j = 0
    · rw [h0]; simp
    have hr := eval₂_reflect_mul_pow (PowerSeries.C (R := E)) (⅟S) (M - j) (B.coeff j) (by have := hB j h0; omega)
    rw [invOf_invOf] at hr
    have hS : S ^ (M - j) * (⅟S) ^ (M - j) = 1 := by rw [← mul_pow, mul_invOf_self, one_pow]
    have hM : S ^ M = S ^ (M - j) * S ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    calc (reflect (M - j) (B.coeff j)).eval₂ PowerSeries.C S * W ^ j
        = (reflect (M - j) (B.coeff j)).eval₂ PowerSeries.C S * ((⅟S) ^ (M - j) * S ^ (M - j)) * W ^ j := by
          rw [mul_comm ((⅟S) ^ (M - j)), hS, mul_one]
      _ = S ^ (M - j) * ((B.coeff j).eval₂ PowerSeries.C (⅟S)) * W ^ j := by rw [← mul_assoc, hr]; ring
      _ = S ^ M * ((B.coeff j).eval₂ PowerSeries.C (⅟S) * (W * ⅟S) ^ j) := by
          rw [hM, mul_pow]
          have : S ^ j * (⅟S) ^ j = 1 := by rw [← mul_pow, mul_invOf_self, one_pow]
          linear_combination (S ^ (M - j) * (B.coeff j).eval₂ PowerSeries.C (⅟S) * W ^ j) * (this.symm)

/-- Shape `i + j ≤ n` gives `deg F_j + j ≤ n`. -/
lemma natDeg_add_le_of_sh (n : ℕ) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) :
    ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ n := fun j hj => by
  have := hsh j _ (leadingCoeff_ne_zero.2 hj); omega

lemma coeff_one_mul (f g : PowerSeries E) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The constant and linear terms of `⅟S`. -/
lemma coeff_invOf (S : PowerSeries E) [Invertible S] :
    PowerSeries.constantCoeff (⅟S) * PowerSeries.constantCoeff S = 1 ∧
      PowerSeries.coeff 1 (⅟S) * PowerSeries.constantCoeff S + PowerSeries.constantCoeff (⅟S) * PowerSeries.coeff 1 S = 0 := by
  have h := invOf_mul_self S
  constructor
  · rw [← map_mul, h, map_one]
  · have := congrArg (PowerSeries.coeff 1) h
    rw [coeff_one_mul, PowerSeries.coeff_one, if_neg one_ne_zero] at this
    linear_combination this

end Gen

section K

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **The chart at infinity for orders.** At an affine point `(ξ, η)` with `ξ ≠ 0`, the order of `B` on `F` is the order
of `Fst M B` on `Fst n F` at `(ξ⁻¹, η·ξ⁻¹)`. -/
theorem ordAff_chart (n M : ℕ) (F B : Biv p) (hF : SmoothCp F)
    (hsh : ∀ i j, ((F.map (mapRingHom ψ)).coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hB : ∀ j, (B.map (mapRingHom ψ)).coeff j ≠ 0 → ((B.map (mapRingHom ψ)).coeff j).natDegree + j ≤ M)
    (ξ η : 𝕂) (hξ : ξ ≠ 0) (h0 : evalAt (F.map (mapRingHom ψ)) ξ η = 0)
    (hsmK : evalAt (dXL (F.map (mapRingHom ψ))) ξ η ≠ 0 ∨ evalAt (derivative (F.map (mapRingHom ψ))) ξ η ≠ 0)
    (hsm' : evalAt (dXL (Fst n (F.map (mapRingHom ψ)))) ξ⁻¹ (η * ξ⁻¹) ≠ 0 ∨
      evalAt (derivative (Fst n (F.map (mapRingHom ψ)))) ξ⁻¹ (η * ξ⁻¹) ≠ 0) :
    ordAff (F.map (mapRingHom ψ)) (B.map (mapRingHom ψ)) ξ η =
      ordAff (Fst n (F.map (mapRingHom ψ))) (Fst M (B.map (mapRingHom ψ))) ξ⁻¹ (η * ξ⁻¹) := by
  set F' := F.map (mapRingHom ψ)
  set B' := B.map (mapRingHom ψ)
  set G := Fst n F'
  have h0' : evalAt G ξ⁻¹ (η * ξ⁻¹) = 0 := by
    have := Fst_eval n F' hsh ξ η hξ
    rw [h0] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hξ)
  set S := (parP G ξ⁻¹ (η * ξ⁻¹)).1
  set W := (parP G ξ⁻¹ (η * ξ⁻¹)).2
  have hS0 : PowerSeries.constantCoeff S = ξ⁻¹ := cc_parP_fst G _ _ h0' hsm'
  have hW0 : PowerSeries.constantCoeff W = η * ξ⁻¹ := cc_parP_snd G _ _ h0'
  have hSu : IsUnit S := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hS0]; exact (inv_ne_zero hξ).isUnit)
  let _ : Invertible S := hSu.invertible
  obtain ⟨hi0, hi1⟩ := coeff_invOf S
  rw [hS0] at hi0 hi1
  have hI0 : PowerSeries.constantCoeff (⅟S) = ξ := by
    field_simp at hi0; exact hi0
  have hSW : evalSerL G S W = 0 := evalSerL_parP_self G _ _ h0' hsm'
  rw [evalSerL_Fst n F' (natDeg_add_le_of_sh n F' hsh)] at hSW
  have hF0 : evalSerL F' (⅟S) (W * ⅟S) = 0 :=
    ((hSu.pow n).mul_right_eq_zero).1 hSW
  have hvel : PowerSeries.coeff 1 (⅟S) ≠ 0 ∨ PowerSeries.coeff 1 (W * ⅟S) ≠ 0 := by
    rcases coeff_one_parP G ξ⁻¹ (η * ξ⁻¹) with h | h
    · left
      intro h1
      rw [h1, hI0, zero_mul, zero_add] at hi1
      exact h ((mul_eq_zero.1 hi1).resolve_left hξ)
    · by_cases h1 : PowerSeries.coeff 1 (⅟S) = 0
      · right
        rw [coeff_one_mul, h1, mul_zero, zero_add, hI0]
        exact mul_ne_zero h hξ
      · exact Or.inl h1
  rw [ordAff_eq_par F B hF ξ η hsmK (⅟S) (W * ⅟S) hI0
    (by rw [map_mul, hW0, hI0, mul_assoc, inv_mul_cancel₀ hξ, mul_one]) hF0 hvel]
  rw [ordAff, evalSerL_Fst M B' hB, mul_comm (S ^ M),
    order_mul_unit _ _ (by rw [map_pow, hS0]; exact pow_ne_zero _ (inv_ne_zero hξ))]

end K

end Risch.AlgC.M4.P7
