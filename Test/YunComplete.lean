import Risch.Rational.YunComplete
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the completeness of Yun's algorithm (task 4a)

The theorem applied to concrete inputs, and negative controls: the validation
inside `squarefreeFactor` rejects wrong factorizations, and in characteristic 2
(outside the theorem's `CharZero` hypothesis) Yun's output does fail it.
-/

namespace Risch.Poly.Test

open CompPoly CPolynomial

/-- Bronstein Example 1.7.2 (p.32): `x⁸ + 6x⁶ + 12x⁴ + 8x² = x² (x² + 2)³`. -/
def bronsteinYun : Poly ℚ := X ^ 8 + C 6 * X ^ 6 + C 12 * X ^ 4 + C 8 * X ^ 2

-- the theorem: Yun's output validates (no evaluation; the proof is general)
example : squarefreeFactor bronsteinYun = some (yun bronsteinYun) :=
  squarefreeFactor_eq_some (by decide +kernel)

/-- Totality on nonzero inputs over `ℚ`. -/
example (A : Poly ℚ) (hA : A ≠ 0) : (squarefreeFactor A).isSome :=
  by rw [squarefreeFactor_eq_some hA]; rfl

-- positive control for the validation
#guard decide (IsSquarefreeFactorization bronsteinYun [1, X, X ^ 2 + C 2])

-- negative controls: wrong product, non-squarefree factor, non-coprime factors
#guard !decide (IsSquarefreeFactorization bronsteinYun [X, 1, X ^ 2 + C 2])
#guard !decide (IsSquarefreeFactorization bronsteinYun [1, 1, X * (X ^ 2 + C 2)])
#guard !decide (IsSquarefreeFactorization (X ^ 2 : Poly ℚ) [X ^ 2])
#guard decide (IsSquarefreeFactorization (X ^ 2 : Poly ℚ) [1, X])
#guard !decide (IsSquarefreeFactorization (X ^ 3 : Poly ℚ) [X, X])

-- characteristic 2: `x² + 1 = (x + 1)²` has derivative 0, Yun's output fails
-- validation, so the `CharZero` hypothesis of the theorem is needed
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

#guard squarefreeFactor (K := ZMod 2) (X ^ 2 + 1) = none
#guard squarefreeFactor (K := ZMod 2) (X ^ 2 + X) = some [X ^ 2 + X]

end Risch.Poly.Test
