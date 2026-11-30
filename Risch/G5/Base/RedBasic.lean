import Risch.G5.RedDefs

/-! Moved verbatim from `Risch.G5.RedBasic` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Valued Risch.GC

section Generic

variable {K : Type*} [Field K]

/-- The branch, when one exists: `Yⁿ = F(ξ + t)` and `Y(0) = η`. -/
lemma brK_spec (n : ℕ) (F : K[X]) (ξ η : K)
    (h : ∃ Y : PowerSeries K, Y ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η) :
    brK n F ξ η ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff (brK n F ξ η) = η := by
  rw [brK, dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Padic

end Risch.G5
