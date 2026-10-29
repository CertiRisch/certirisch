import Risch.Rational.Integrate

/-!
# Tests for the "no rational root" certificate mod a prime

Compiled evaluation (`#guard`); the certificate search computes gcds
(`contentScale`), so it is not run in the kernel. Negative controls:
polynomials with a rational root, or with a root modulo every prime, get no
certificate, and a prime dividing the leading coefficient is refused.
-/

namespace Risch.Poly.NoRootModTest

open CompPoly CPolynomial Risch Risch.Poly

-- positive: `z² + 1` and `z² − 2` have no root mod 3
#guard noRootPrime (X ^ 2 + 1 : Poly ℚ) = some 3
#guard noRootPrime (X ^ 2 - C 2 : Poly ℚ) = some 3
-- the theorem, applied
example (h : noRootPrime (X ^ 2 + 1 : Poly ℚ) = some 3) (a : ℚ) :
    (toPoly (X ^ 2 + 1 : Poly ℚ)).eval a ≠ 0 :=
  noRootPrime_spec h a

-- negative controls: a rational root (1/2) is never certified away
#guard noRootPrime ((C 2 * X - 1) * (X ^ 2 + 1) : Poly ℚ) = none
-- no rational root, but a root mod every prime: no certificate; the complete
-- search still answers
#guard noRootPrime ((X ^ 2 - C 2) * (X ^ 2 - C 3) * (X ^ 2 - C 6) : Poly ℚ) = none
#guard rationalRoots ((X ^ 2 - C 2) * (X ^ 2 - C 3) * (X ^ 2 - C 6) : Poly ℚ) = []
-- a prime dividing the leading coefficient is refused (`3z² + 1` has no root
-- mod 3 only because the leading term vanishes)
#guard noRootMod [1, 0, 3] 3 = false
#guard noRootMod [1, 0, 1] 3 = true

-- the integrator: `1/(x² + 1)` takes the certified branch
def isNeeds : RationalIntegral → Bool
  | .needsAlgebraicExtension _ => true
  | _ => false

#guard isNeeds (integrateRational ⟨1, X ^ 2 + 1, by decide +kernel⟩)

end Risch.Poly.NoRootModTest
