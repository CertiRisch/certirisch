import Risch.Rational.HermiteReduce

/-!
# Tests for the executable Hermite reduction

`#eval`/`#guard` run compiled code. Results are compared with `RatFn.Equiv`
(semantic equality), never with `=` on unnormalized data (CLAUDE.md).
Correctness for all inputs is `RatFn.hermiteReduce_spec`; these tests check
the output against Bronstein's printed answer and the defining identity on a
family of inputs.
-/

namespace Risch.RatFn.HermiteTest

open CompPoly CPolynomial

/-- `f ≡ g′ + h` and `h` has a squarefree denominator (`gcd(den, den′) = 1`). -/
def check (f : RatFn ℚ) : Bool :=
  let r := hermiteReduce f
  decide (f.Equiv (r.1.deriv + r.2)) &&
    decide (gcdMonic r.2.den (derivative r.2.den) = 1)

/-! ## Bronstein Example 2.2.1 (pp.40–41) -/

def exA : Poly ℚ := X ^ 7 - C 24 * X ^ 4 - C 4 * X ^ 2 + C 8 * X - C 8
def exD : Poly ℚ := X ^ 8 + C 6 * X ^ 6 + C 12 * X ^ 4 + C 8 * X ^ 2
def ex : RatFn ℚ := ⟨exA, exD, by decide +kernel⟩

/-- Printed `g = 1/x + 6x/(x² + 2)² − (x − 3)/(x² + 2)`, over `x(x² + 2)²`. -/
def exG : RatFn ℚ :=
  ⟨(X ^ 2 + C 2) ^ 2 + C 6 * X ^ 2 - (X - C 3) * X * (X ^ 2 + C 2), X * (X ^ 2 + C 2) ^ 2,
    by decide +kernel⟩

/-- Printed `h = 1/x`. -/
def exH : RatFn ℚ := ⟨1, X, by decide +kernel⟩

/-- info: (#[4, 6, 8, 3], #[0, 4, 0, 4, 0, 1], #[1], #[0, 1]) -/
#guard_msgs in
#eval let r := hermiteReduce ex; (r.1.num, r.1.den, r.2.num, r.2.den)

#guard (hermiteReduce ex).1.Equiv exG
#guard (hermiteReduce ex).2.Equiv exH
#guard check ex

/-! ## The `exists_hermite` sanity cases, executably -/

def invX2 : RatFn ℚ := ⟨1, X ^ 2, by decide +kernel⟩
def invX : RatFn ℚ := ⟨1, X, by decide +kernel⟩
def negInvX : RatFn ℚ := ⟨-1, X, by decide +kernel⟩
def twoXOver : RatFn ℚ := ⟨C 2 * X, C 2 * X ^ 3, by decide +kernel⟩

-- `1/x² = (−1/x)′ + 0`
#guard (hermiteReduce invX2).1.Equiv negInvX
#guard (hermiteReduce invX2).2.Equiv 0
-- `1/x = 0′ + 1/x`
#guard (hermiteReduce invX).1.Equiv 0
#guard (hermiteReduce invX).2.Equiv invX
-- polynomial input: `g = 0`
#guard (hermiteReduce (ofPoly (X ^ 3 + C 2 : Poly ℚ))).1.Equiv 0
-- unnormalized input `2x/(2x³)`
#guard check twoXOver

/-! ## A family: `A / ∏ fᵢ^eᵢ`, multiplicities up to 5 (as in `Test/Squarefree`) -/

def factors : List (Poly ℚ) :=
  [X, X + 1, X - C 2, X ^ 2 + 1, X ^ 2 - C 3, X ^ 3 + X + 1, X ^ 2 + X + C 5]

def dens : List (Poly ℚ) :=
  (List.range 5).flatMap fun e₁ => (List.range 5).flatMap fun e₂ =>
    (List.range 3).map fun e₃ =>
      C (2 / 3 : ℚ) * (factors[e₁]!) ^ (e₂ + 1) * (factors[e₁ + 2]!) ^ (e₃ + 1) *
        (factors[6]!) ^ ((e₁ + e₂) % 3 + 1)

def family : List (RatFn ℚ) :=
  dens.filterMap fun d =>
    if h : d = 0 then none else some ⟨X ^ 4 - C 3 * X + C 7, d, h⟩

#guard family.length == 75
#guard family.all check

end Risch.RatFn.HermiteTest
