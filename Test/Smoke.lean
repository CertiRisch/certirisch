import Risch

/-!
# Smoke tests for the differential-field API

These are deliberately tiny: they check that the definitions are usable and
that the basic lemmas fire.  They are not the integration corpus; that lives
in `Test/Corpus/`.
-/

namespace Risch

open scoped Differential

section TrivialDerivation

/-- The zero derivation, used here only as a sanity-check instance. -/
local instance : Differential ℚ := ⟨0⟩

example : (0 : ℚ) ∈ Constants ℚ := by simp

example (n : ℕ) : (n : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  simp

example (n : ℤ) : (n : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  simp

example : (3 : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  exact deriv_natCast 3

example (x y : ℚ) : (x * y)′ = x′ * y + x * y′ := by
  rw [Derivation.leibniz]
  ring

example (x : ℚ) : (x⁻¹)′ = -(x⁻¹ ^ 2) * x′ := by
  rw [Derivation.leibniz_inv]
  simp

end TrivialDerivation

end Risch
