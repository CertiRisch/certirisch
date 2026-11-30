import Risch.G5.K.S5Prep
import Risch.G5.Base.S5Prep

/-!
# K0-3 step 4: ADR 0038 P4, part 19 over `K`: Gauss normalization

`gauss_normσ`: nonzero coordinates `b` can be scaled by `c ∈ K`, `c ≠ 0`, so that every coefficient of
`c⁻¹·b` is integral at `σ₀` and one of them is a unit (`c` is a coefficient of largest norm).
`main`'s `gauss_norm` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]` (class σ (kind 1), for
every `σ₀`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem gauss_normσ (σ₀ : K →+* ℚ_[p]) {n : ℕ} (b : Fin n → K[X]) (hb : ∃ j, b j ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ j i, ‖σ₀ (c⁻¹ * (b j).coeff i)‖ ≤ 1) ∧
      ∃ j i, ‖σ₀ (c⁻¹ * (b j).coeff i)‖ = 1 := by
  classical
  set S : Finset ((_ : Fin n) × ℕ) := Finset.univ.sigma fun j => Finset.range ((b j).natDegree + 1)
  obtain ⟨j₁, hj₁⟩ := hb
  have hS : S.Nonempty := ⟨⟨j₁, 0⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨x₀, hx₀S, hx₀⟩ := S.exists_max_image (fun x => ‖σ₀ ((b x.1).coeff x.2)‖) hS
  set c := (b x₀.1).coeff x₀.2
  have hc : c ≠ 0 := by
    intro h0
    apply hj₁
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ (b j₁).natDegree
    · have := hx₀ ⟨j₁, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩)
      change ‖σ₀ ((b j₁).coeff i)‖ ≤ ‖σ₀ c‖ at this
      rw [h0, map_zero, norm_zero] at this
      exact (map_eq_zero_iff σ₀ σ₀.injective).1 (norm_le_zero_iff.1 this)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcn : 0 < ‖σ₀ c‖ := norm_pos_iff.2 ((map_ne_zero_iff σ₀ σ₀.injective).2 hc)
  refine ⟨c, hc, fun j i => ?_, x₀.1, x₀.2, ?_⟩
  · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hcn, mul_one]
    by_cases hi : i ≤ (b j).natDegree
    · exact hx₀ ⟨j, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]; exact hcn.le
  · rw [map_mul, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_cancel₀ hcn.ne'

end Risch.G5.K
