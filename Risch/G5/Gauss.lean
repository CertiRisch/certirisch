import Risch.G5.S5Prep

/-!
# ADR 0038 P4, part 19: Gauss normalization

`gauss_norm`: nonzero coordinates `b` can be scaled by a rational `c ≠ 0` so that every coefficient
of `c⁻¹·b` is `p`-integral and one of them is a `p`-unit (`c` is a coefficient of largest norm).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem gauss_norm {n : ℕ} (b : Fin n → ℚ[X]) (hb : ∃ j, b j ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ (∀ j i, ‖((c⁻¹ * (b j).coeff i : ℚ) : ℚ_[p])‖ ≤ 1) ∧
      ∃ j i, ‖((c⁻¹ * (b j).coeff i : ℚ) : ℚ_[p])‖ = 1 := by
  classical
  set S : Finset ((_ : Fin n) × ℕ) := Finset.univ.sigma fun j => Finset.range ((b j).natDegree + 1)
  obtain ⟨j₁, hj₁⟩ := hb
  have hS : S.Nonempty := ⟨⟨j₁, 0⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨x₀, hx₀S, hx₀⟩ := S.exists_max_image (fun x => ‖(((b x.1).coeff x.2 : ℚ) : ℚ_[p])‖) hS
  set c := (b x₀.1).coeff x₀.2
  have hc : c ≠ 0 := by
    intro h0
    apply hj₁
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ (b j₁).natDegree
    · have := hx₀ ⟨j₁, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩)
      change ‖(((b j₁).coeff i : ℚ) : ℚ_[p])‖ ≤ ‖((c : ℚ) : ℚ_[p])‖ at this
      rw [h0, Rat.cast_zero, norm_zero] at this
      exact_mod_cast norm_le_zero_iff.1 this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcn : 0 < ‖((c : ℚ) : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hc)
  refine ⟨c, hc, fun j i => ?_, x₀.1, x₀.2, ?_⟩
  · push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hcn, mul_one]
    by_cases hi : i ≤ (b j).natDegree
    · exact hx₀ ⟨j, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), Rat.cast_zero, norm_zero]; exact hcn.le
  · push_cast
    rw [norm_mul, norm_inv]
    exact inv_mul_cancel₀ hcn.ne'

end Risch.G5
