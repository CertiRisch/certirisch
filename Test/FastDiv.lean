import Risch.Rational.FastDiv

/-! Tests for `Risch/Rational/FastDiv.lean`: the fast operations compute what
CompPoly's do on small examples (kernel-decided), with negative controls. -/

open CompPoly CPolynomial

namespace Risch.FastDivTest

-- `gcd(x² − 1, x² − 2x + 1) = x − 1`, by `gcdU`; and it agrees with `gcdMonic`.
example : gcdU (X ^ 2 - C 1 : Poly ℚ) (X ^ 2 - C 2 * X + C 1) = X - C 1 := by decide +kernel
example : gcdU (X ^ 2 - C 1 : Poly ℚ) (X ^ 2 - C 2 * X + C 1) =
    gcdMonic (X ^ 2 - C 1 : Poly ℚ) (X ^ 2 - C 2 * X + C 1) := by decide +kernel
-- negative controls: not `x + 1`, and coprime inputs give `1`
example : gcdU (X ^ 2 - C 1 : Poly ℚ) (X ^ 2 - C 2 * X + C 1) ≠ X + C 1 := by decide +kernel
example : gcdU (X ^ 2 + C 1 : Poly ℚ) (X - C 3) = C 1 := by decide +kernel
-- `divR` and `modU`
example : divR (X ^ 3 - C 1 : Poly ℚ) (X - C 1) = X ^ 2 + X + C 1 := by decide +kernel
example : divR (X ^ 3 - C 1 : Poly ℚ) (X - C 1) ≠ X ^ 2 + C 1 := by decide +kernel
example : modU (X ^ 3 : Poly ℚ) (C 2 * X - C 2) = C 1 := by decide +kernel
-- `normalizeR` reduces `(2x − 2)/(4x² − 4) = 1/(2x + 2)`, with a monic denominator `x + 1`
example : (RatFn.normalizeR ⟨C 2 * X - C 2, C 4 * X ^ 2 - C 4, by decide +kernel⟩ : RatFn ℚ) =
    ⟨C (1/2), X + C 1, by decide +kernel⟩ := by decide +kernel

end Risch.FastDivTest
