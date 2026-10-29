import Risch.Rational.Resultant

/-!
# Tests for the executable resultant

Values computed by hand from `res(f, g) = lc(f)^(deg g) · ∏_{f(a)=0} g(a)`.
Correctness for all inputs is `Risch.Poly.toPoly_resultant`.
-/

namespace Risch.Poly.ResultantTest

open CompPoly CPolynomial

-- `res(x² − 1, x − 2) = (1 − 2)(−1 − 2) = 3`
#guard resultant (X ^ 2 - 1 : Poly ℚ) (X - C 2) = 3
-- swapped order: `(−1)^(2·1) · 3 = 3`
#guard resultant (X - C 2 : Poly ℚ) (X ^ 2 - 1) = 3
-- a common root gives `0`
#guard resultant (X ^ 2 - 1 : Poly ℚ) (X - 1) = 0
-- `res(x³, 2x² + 3) = (0 + 3)³ = 27`, and swapping multiplies by `(−1)^(3·2) = 1`
#guard resultant (X ^ 3 : Poly ℚ) (C 2 * X ^ 2 + C 3) = 27
#guard resultant (C 2 * X ^ 2 + C 3 : Poly ℚ) (X ^ 3) = 27
-- constants: `res(f, c) = c^(deg f)`
#guard resultant (X ^ 2 + X + 1 : Poly ℚ) (C 5) = 25
-- explicit sizes: `res(x − 1, x − 2)` at sizes `(2, 1)` is `(−1)^1 · 1 · res = 1`
#guard resultantMN (X - 1 : Poly ℚ) (X - C 2) 2 1 = 1

end Risch.Poly.ResultantTest
