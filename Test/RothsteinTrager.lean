import Risch.Rational.RothsteinTrager

/-!
# Tests for the Rothstein–Trager resultant by interpolation

Correctness for all inputs with `deg A < deg D` is
`Risch.Poly.toPoly_rtResultant`; these check hand-computed values.
-/

namespace Risch.Poly.RTTest

open CompPoly CPolynomial

-- `∫ 2x/(x² − 2)`: `R(z) = res(x² − 2, (2 − 2z)x) = −2(2 − 2z)² = −8(z − 1)²`
#guard rtResultant (C 2 * X : Poly ℚ) (X ^ 2 - C 2) = C (-8) * (X - 1) ^ 2
-- `∫ 1/(x² − 2)`: `R(z) = res(x² − 2, 1 − 2zx) = (1 − 2√2 z)(1 + 2√2 z) = 1 − 8z²`,
-- with irrational roots `±1/(2√2)`
#guard rtResultant (1 : Poly ℚ) (X ^ 2 - C 2) = 1 - C 8 * X ^ 2
-- `∫ 1/x`: `R(z) = res(x, 1 − z) = 1 − z`, root `1`
#guard rtResultant (1 : Poly ℚ) X = 1 - X

end Risch.Poly.RTTest
