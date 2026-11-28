import Risch.G5.Base.PowSer

/-! Moved verbatim from `Risch.G5.RankLeftInv` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_le_inv_of_lt_one (z : ℚ_[p]) (h : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one z 0).1 (by simpa using h)
  simpa using this

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i hi => norm_le_inv_of_lt_one _ (h i hi)) hp1

end Risch.G5
