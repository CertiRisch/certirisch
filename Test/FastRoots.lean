import Risch.Rational.FastRoots

/-!
# Tests for the fast rational-root finder (task 8b, cheap version)

Compiled evaluation (`#guard`). The negative controls show that the exact
check `R(a) = 0` is what makes the output trustworthy: the `p`-adic stage
does produce non-roots, and they are discarded.
-/

namespace Risch.Poly.FastRootsTest

open CompPoly CPolynomial Risch.Poly

/-- Sorted, so that comparisons do not depend on the order of the output. -/
def sorted (l : List ℚ) : List ℚ := l.mergeSort fun a b => decide (a ≤ b)

def prodX (n : ℕ) : Poly ℚ := ((List.range n).map fun i => (X - C ((i : ℚ) + 1))).prod

#guard sorted (fastRationalRoots ((X - C (1 / 2 : ℚ)) * (X + C (3 / 7)) * (X ^ 2 + 1))) =
  [-3 / 7, 1 / 2]
#guard sorted (fastRationalRoots (prodX 20)) = (List.range 20).map fun i => ((i : ℚ) + 1)
-- the H-big2 roots (near 10⁹), where the divisor search times out
#guard sorted (fastRationalRoots
    ((X - C (1000000007 : ℚ)) * (X - C (998244353 / 3 : ℚ)) * (X + C 5))) =
  [-5, 998244353 / 3, 1000000007]
-- repeated roots (the squarefree part is used)
#guard sorted (fastRationalRoots ((X - C (2 : ℚ)) ^ 3 * (X + 1) ^ 2)) = [-1, 2]

-- negative controls: irrational roots give no output, although the `p`-adic
-- stage yields candidates (x² + 1 has two simple roots mod 5)
#guard fastRationalRoots (X ^ 2 + 1 : Poly ℚ) = []
#guard ((candidatesModP [1, 0, 1] 5).getD []).length = 2
#guard fastRationalRoots (X ^ 2 - C 2 : Poly ℚ) = []
-- an unsuitable prime is refused (5 divides the leading coefficient)
#guard (candidatesModP [1, 0, 5] 5).isNone

end Risch.Poly.FastRootsTest
