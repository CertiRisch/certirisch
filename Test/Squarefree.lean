import Risch.Rational.Squarefree

/-!
# Tests for squarefree factorization

`#guard` evaluates the executable code (compiled, no proof term). Proofs about
concrete polynomials use Bézout certificates checked by `decide +kernel`, never
gcds in the kernel (ADR 0003 §6).
-/

namespace Risch.Poly.Test

open CompPoly CPolynomial

/-- Bronstein Example 1.7.2 (p.32): `x⁸ + 6x⁶ + 12x⁴ + 8x² = x² (x² + 2)³`. -/
def bronstein : Poly ℚ := X ^ 8 + C 6 * X ^ 6 + C 12 * X ^ 4 + C 8 * X ^ 2

#guard squarefreeFactor bronstein = some [1, X, X ^ 2 + C 2]

-- a leading coefficient and two multiplicities: `3 (x − 1)³ (x + 1)`
#guard squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 1) : Poly ℚ) = some [X + 1, 1, X - 1]
-- squarefree input
#guard squarefreeFactor (X ^ 2 - C 2 : Poly ℚ) = some [X ^ 2 - C 2]
-- constants and zero
#guard squarefreeFactor (C 5 : Poly ℚ) = some [1]
#guard squarefreeFactor (0 : Poly ℚ) = none
-- an irreducible quadratic and a linear factor with the same multiplicity
#guard squarefreeFactor ((X ^ 2 + 1) ^ 2 * (X - C 3) ^ 2 : Poly ℚ) =
  some [1, (X ^ 2 + 1) * (X - C 3)]

/-- Completeness evidence (not a proof): Yun's output validates on products
`∏ fᵢ^eᵢ` of distinct monic factors, multiplicities up to 5. -/
def factors : List (Poly ℚ) :=
  [X, X + 1, X - C 2, X ^ 2 + 1, X ^ 2 - C 3, X ^ 3 + X + 1, X ^ 2 + X + C 5]

def products : List (Poly ℚ) :=
  (List.range 5).flatMap fun e₁ => (List.range 5).flatMap fun e₂ =>
    (List.range 3).map fun e₃ =>
      C (2 / 3 : ℚ) * (factors[e₁]!) ^ (e₂ + 1) * (factors[e₁ + 2]!) ^ (e₃ + 1) *
        (factors[6]!) ^ ((e₁ + e₂) % 3 + 1)

#guard products.length == 75
#guard products.all fun p => (squarefreeFactor p).isSome

/-! ## Kernel-checked squarefreeness by Bézout certificate -/

-- `x² + 2` is squarefree: `(1/2)·(x² + 2) + (−x/4)·(2x) = 1`.
theorem sq_x2_add_2 : Squarefree (CPolynomial.toPoly (X ^ 2 + C 2 : Poly ℚ)) :=
  squarefree_of_bezout (u := C (1 / 2)) (v := C (-1 / 4) * X) (by decide +kernel)

end Risch.Poly.Test
