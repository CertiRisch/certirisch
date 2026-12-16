import Risch.Rational.PolyDivCsimp

/-! ADR 0065 amendment D, **G5** (fast CompPoly division, `@[csimp]`): `/` and `%` by a non-monic divisor and by `0`,
  against values worked out by hand (CompPoly's `%` is `lc(q)⁻¹` times the remainder), and the division identity.
 Imports only the module under test and modules upstream of it, so that it can serve as a body of the
  mutation spec `notes/decisions/0065D-mutants-G5.json` (harness rule 10). -/

namespace Adr65AmendDG5Tests

open CompPoly

/-- `Σ csᵢ Xⁱ`. -/
def oq (cs : List ℚ) : CPolynomial ℚ :=
  ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum
def oz (cs : List ℤ) : CPolynomial ℚ := oq (cs.map (Int.cast : ℤ → ℚ))

/-! ## G5 -/

-- `(x³ + 2x + 1) = (2x + 1)·(x²/2 − x/4 + 9/8) − 1/8`; CompPoly's `%` is `(1/2)·(−1/8) = −1/16`
#guard oz [1, 2, 0, 1] / oz [1, 2] == oq [9/8, -1/4, 1/2]
#guard oz [1, 2, 0, 1] % oz [1, 2] == oq [-1/16]
#guard let a := oz [1, 2, 0, 1]; let b := oz [1, 2]
  (a / b) * b + CPolynomial.C b.leadingCoeff * (a % b) == a
-- monic divisor: the ordinary remainder
#guard oz [1, 2, 0, 1] % oz [1, 1] == oz [-2]
-- by zero (CompPoly's conventions: `p / 0 = 0`, `p % 0 = 0`)
#guard oz [1, 2, 0, 1] / (0 : CPolynomial ℚ) == 0 && oz [1, 2, 0, 1] % (0 : CPolynomial ℚ) == 0
-- a smaller degree: quotient `0`, remainder `lc⁻¹·p`
#guard oz [1, 2] / oz [0, 0, 3] == 0 && oz [1, 2] % oz [0, 0, 3] == oq [1/3, 2/3]

end Adr65AmendDG5Tests
