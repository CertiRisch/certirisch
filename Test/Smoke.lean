import Risch

/-!
# Smoke tests for the differential-field API

These are deliberately tiny: they check that the definitions are usable and
that the basic lemmas fire.  They are not the integration corpus; that lives
in `Test/Corpus/`.
-/

namespace Risch

section TrivialDerivation

/-- The zero derivation, used here only as a sanity-check instance. -/
local instance : HasDerivation ℚ := ⟨0⟩

example : (0 : ℚ) ∈ Constants ℚ := by simp

example (n : ℕ) : (n : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  exact HasDerivation.map_natCast n

example (n : ℤ) : (n : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  exact HasDerivation.map_intCast n

example : (3 : ℚ) ∈ Constants ℚ := by
  rw [mem_constants_iff]
  exact HasDerivation.map_ofNat 3

example (x y : ℚ) : D (x * y) = D x * y + x * D y :=
  HasDerivation.leibniz x y

example (x : ℚ) : D x⁻¹ = -(x⁻¹ ^ 2) * D x := by
  rw [Derivation.leibniz_inv]
  simp

end TrivialDerivation

end Risch
