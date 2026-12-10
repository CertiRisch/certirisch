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

/-! ### Compiled code: the `@[csimp]` fast paths (ADR 0051 fixes (A), (A′))

`#guard` runs compiled code, so `divR` here is `divRFast` and `normalizeR` is `normalizeRFast`
(`divR_eq_divRFast`, `normalizeR_eq_normalizeRFast`). Each fast path is compared with CompPoly's
`/` and with `RatFn.normalize`, which share no code with the fast paths; then the `≠` guards are the
negative controls. -/

def pq : List (Poly ℚ × Poly ℚ) :=
  [ (X ^ 3 - C 1, C 1),                 -- q = 1: no division
    (X ^ 3 - C 1, X - C 1),             -- q monic: no scaling
    (X ^ 3 - C 1, C 2 * X - C 2),       -- q not monic: divR's own body
    (0, X + C 5), (C 7, C 3) ]
#guard pq.all fun (p, q) => divR p q == p / q
#guard pq.all fun (p, q) => divRFast p q == p / q
#guard divR (X ^ 3 - C 1 : Poly ℚ) (X - C 1) == X ^ 2 + X + C 1
#guard divR (X ^ 3 - C 1 : Poly ℚ) (C 1) == X ^ 3 - C 1
#guard divR (X ^ 3 - C 1 : Poly ℚ) (C 2 * X - C 2) == C (1/2) * (X ^ 2 + X + C 1)
-- negative controls: a wrong quotient on each path is told apart
#guard divR (X ^ 3 - C 1 : Poly ℚ) (C 1) != X ^ 2 + X + C 1
#guard divR (X ^ 3 - C 1 : Poly ℚ) (X - C 1) != X ^ 2 + C 1
#guard divR (X ^ 3 - C 1 : Poly ℚ) (C 2 * X - C 2) != X ^ 2 + X + C 1

def rf (n d : Poly ℚ) : RatFn ℚ := if h : d = 0 then ⟨0, 1, by decide⟩ else ⟨n, d, h⟩
def fs : List (RatFn ℚ) :=
  [ rf (C 1) (X + C 1),                 -- gcd 1, monic denominator: no scaling
    rf (C 1) (C 2 * X),                 -- gcd 1, denominator not monic: scaled
    rf (X ^ 2 - C 1) (X - C 1),         -- monic gcd, monic quotient
    rf (C 2 * X - C 2) (C 4 * X ^ 2 - C 4),  -- monic gcd, quotient not monic
    rf 0 (C 3 * X) ]                    -- zero numerator
#guard fs.all fun f => RatFn.normalizeR f == RatFn.normalize f
#guard fs.all fun f => RatFn.normalizeRFast f == RatFn.normalize f
#guard RatFn.normalizeR (rf (C 1) (C 2 * X)) == rf (C (1/2)) X
#guard RatFn.normalizeR (rf (X ^ 2 - C 1) (X - C 1)) == rf (X + C 1) (C 1)
#guard RatFn.normalizeR (rf 0 (C 3 * X)) == rf 0 (C 1)
-- negative controls: unscaled, and unreduced, results are told apart
#guard RatFn.normalizeR (rf (C 1) (C 2 * X)) != rf (C 1) (C 2 * X)
#guard RatFn.normalizeR (rf (X ^ 2 - C 1) (X - C 1)) != rf (X ^ 2 - C 1) (X - C 1)

end Risch.FastDivTest
