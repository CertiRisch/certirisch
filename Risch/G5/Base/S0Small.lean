import Risch.G5.Base.DiscData

/-! Moved verbatim from `Risch.G5.S0Small` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

lemma norm_natCast_le_one' (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (m : ℤ)
  simpa using this

lemma mul_le_one_of {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (_hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- Small times integral is small. -/
lemma small_mul_int (F G : PowerSeries ℚ_[p]) (hF : ∀ k, ‖PowerSeries.coeff k F‖ < 1) (hG : IntPS G)
    (k : ℕ) : ‖PowerSeries.coeff k (F * G)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun ab _ => ?_
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hG _)) (hF _)

end Risch.G5
