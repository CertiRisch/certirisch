import Risch.G5.Base.SheetSep

/-! Moved verbatim from `Risch.G5.ShiftSmall` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma norm_ι (z : ℤ_[p]) : ‖ι z‖ = ‖z‖ := PadicInt.norm_coe z

lemma mem_max_iff (z : ℤ_[p]) : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖z‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

end Risch.G5
