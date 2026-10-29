import Risch.Rational.RationalRoots

/-!
# Tests for rational-root finding

Soundness and completeness (for `R(0) ≠ 0`) are
`Risch.Poly.mem_rationalRoots` and `Risch.Poly.mem_rationalRoots_of_eval_eq_zero`.
-/

namespace Risch.Poly.RationalRootsTest

open CompPoly CPolynomial

-- `−8(z − 1)²` (the `∫ 2x/(x² − 2)` resultant): root `1`, listed once
#guard rationalRoots (C (-8) * (X - 1) ^ 2 : Poly ℚ) = [1]
-- `1 − 8z²`: roots `±1/(2√2)`, none rational
#guard rationalRoots (1 - C 8 * X ^ 2 : Poly ℚ) = []
-- `(2z − 1)(3z + 2)(z² + 1)`: rational roots `1/2`, `−2/3`
#guard (rationalRoots ((C 2 * X - 1) * (C 3 * X + C 2) * (X ^ 2 + 1) : Poly ℚ)).toFinset =
  {1 / 2, -2 / 3}
-- fractional coefficients: `z²/6 − z/6 − 1/3 = (z − 2)(z + 1)/6`
#guard (rationalRoots (C (1/6) * X ^ 2 - C (1/6) * X - C (1/3) : Poly ℚ)).toFinset = {2, -1}

end Risch.Poly.RationalRootsTest
