import Risch.Rational.HenselRoots

/-!
# Tests for the rational-root finder `fastRationalRoots`

Compiled evaluation (`#guard`). The negative controls show that the exact
check `R(a) = 0` is what makes the output trustworthy: the `p`-adic stage
does produce non-roots, and they are discarded. The last section tests the complete method of
ADR 0007, option 2 (the body since 2026-11-08), against the gap of the earlier body.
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

/-! ## The complete method (ADR 0007, option 2) -/

/-- The product of the primes below 2000 (843 digits). -/
def bigP : ℚ := ((smallPrimes 2000).map fun p : ℕ => (p : ℚ)).prod

/-- `(z − 1)(z − (1 + P))`: every prime below 2000 divides the discriminant. -/
def gapPoly : Poly ℚ := (X - C 1) * (X - C (1 + bigP))

/-- The earlier body (its helpers are kept): the primes below 2000, rational reconstruction. -/
def oldBody (R : Poly ℚ) : List ℚ :=
  let F := primIntCoeffs R
  if F.length ≤ 1 then []
  else ((((smallPrimes 2000).findSome? (candidatesModP F)).getD []).filter fun r =>
    R.eval r == 0).dedup

-- the gap (ADR 0007, Appendix H): the earlier body finds neither root; the new one finds both
#guard oldBody gapPoly = []
#guard sorted (fastRationalRoots gapPoly) = [1, 1 + bigP]
-- the root 0 (the factor z is split off), alone and with others
#guard fastRationalRoots (X ^ 3 : Poly ℚ) = [0]
#guard sorted (fastRationalRoots (X ^ 2 * (X - C (2 / 3 : ℚ)) * (X + C (5 / 7)))) = [-5 / 7, 0, 2 / 3]
-- a non-monic input whose roots have denominators dividing the leading coefficient
#guard sorted (fastRationalRoots ((C 6 * X - C 1) * (C 35 * X + C 2) * (X - C 1000003))) =
  [-2 / 35, 1 / 6, 1000003]
-- no rational roots, and the zero polynomial (completeness assumes `R ≠ 0`)
#guard fastRationalRoots (X ^ 3 - C 2 * X + C 5 : Poly ℚ) = []
#guard fastRationalRoots (0 : Poly ℚ) = []
-- the Bézout witness is checked: the computed one passes, a forged `(u, v) = (1, 0)` does not
#guard (O2.bezoutZ (O2.monicT [-1, 0, 1])).isSome
#guard !(O2.ofIntList [1] * O2.ofIntList [-1, 0, 1] +
    O2.ofIntList [0] * derivative (O2.ofIntList [-1, 0, 1]) == C 1)

/-- The completeness statement (O2-C), as signed off. -/
example {R : Poly ℚ} (hR : toPoly R ≠ 0) {r : ℚ} (hr : (toPoly R).eval r = 0) :
    r ∈ fastRationalRoots R :=
  mem_fastRationalRoots_of_eval_eq_zero hR hr

end Risch.Poly.FastRootsTest
