import Risch.Tower.Frac

/-! Tests for ADR 0051's FQ fix (B): `Frac`'s `Mul`, `Add`, `Sub` and `Neg` run Henrici's
product and sum in compiled code (`@[csimp]` lemmas in `Risch/Tower/Frac.lean`;
`Risch/Rational/Henrici.lean`).

`#guard` runs compiled code, so `f * g` here is `Frac.mulH`. Each result is compared with
`RatFn.normalize` of the unreduced product or sum, which shares no code with Henrici's (it is
CompPoly's `gcdMonic` and `/`). The `!=` guards are the negative controls. The inputs cover each
branch: zero operands, polynomials, cancellation across the operands (`g₁, g₂ ≠ 1`), equal and
overlapping denominators (`g ≠ 1`), a sum whose `t` shares a factor with `g` (`h ≠ 1`), and a sum
that cancels to `0` (`t = 0`); over `ℚ` and over `Frac ℚ` (Henrici inside Henrici). -/

open CompPoly CPolynomial

namespace Risch.FracHenriciTest

def rf {K : Type} [Field K] [DecidableEq K] (n d : Poly K) : RatFn K :=
  if h : d = 0 then ⟨0, 1, one_ne_zero⟩ else ⟨n, d, h⟩
def fr {K : Type} [Field K] [DecidableEq K] (n d : Poly K) : Frac K := Frac.mk (rf n d)

/-- Over `ℚ`. -/
def xs : List (Frac ℚ) :=
  [ fr 0 (C 1),                                   -- zero
    fr (C 3) (C 1),                               -- a constant
    fr (X ^ 2 + C 1) (C 1),                       -- a polynomial
    fr (C 1) (X * (X + C 1)),                     -- 1/(x(x+1))
    fr (C 1) (X * (X - C 1)),                     -- 1/(x(x−1)): with the last, g = x, h = x
    fr (X + C 1) (X - C 1),                       -- (x+1)/(x−1)
    fr (X - C 1) (X + C 1),                       -- its inverse: full cancellation in a product
    fr (C 2 * X) (X ^ 2 - C 2),
    fr (-(C 1)) (X * (X + C 1)) ]                 -- minus the fourth: sums cancel to 0

def okMul (f g : Frac ℚ) : Bool := (f * g).1 == RatFn.normalize (f.1 * g.1)
def okAdd (f g : Frac ℚ) : Bool := (f + g).1 == RatFn.normalize (f.1 + g.1)
def okSub (f g : Frac ℚ) : Bool := (f - g).1 == RatFn.normalize (f.1 - g.1)
def okNeg (f : Frac ℚ) : Bool := (-f).1 == RatFn.normalize (-f.1)

#guard xs.all fun f => xs.all fun g => okMul f g
#guard xs.all fun f => xs.all fun g => okAdd f g
#guard xs.all fun f => xs.all fun g => okSub f g
#guard xs.all okNeg

-- Specific answers, each on one branch.
-- `h ≠ 1`: 1/(x(x+1)) + 1/(x(x−1)) = 2/((x+1)(x−1))
#guard (fr (C 1) (X * (X + C 1)) + fr (C 1) (X * (X - C 1)) : Frac ℚ).1 ==
  rf (C 2) (X ^ 2 - C 1)
-- `t = 0`
#guard (fr (C 1) (X * (X + C 1)) + fr (-(C 1)) (X * (X + C 1)) : Frac ℚ).1 == rf 0 (C 1)
-- `g₁, g₂ ≠ 1`: ((x+1)/(x−1)) · ((x−1)/(x+1)) = 1
#guard (fr (X + C 1) (X - C 1) * fr (X - C 1) (X + C 1) : Frac ℚ).1 == rf (C 1) (C 1)
-- a zero operand
#guard (fr 0 (C 1) * fr (X + C 1) (X - C 1) : Frac ℚ).1 == rf 0 (C 1)
-- negative controls: the unreduced product and sum are told apart
#guard (fr (C 1) (X * (X + C 1)) + fr (C 1) (X * (X - C 1)) : Frac ℚ).1 !=
  rf (C 2 * X) (X * (X ^ 2 - C 1))
#guard (fr (X + C 1) (X - C 1) * fr (X - C 1) (X + C 1) : Frac ℚ).1 !=
  rf (X ^ 2 - C 1) (X ^ 2 - C 1)
#guard (fr (C 1) (X * (X + C 1)) + fr (-(C 1)) (X * (X + C 1)) : Frac ℚ).1 !=
  rf 0 (X * (X + C 1))

/-- Over `Frac ℚ`: coefficients are themselves fractions, so their arithmetic is Henrici's too. -/
def a : Frac ℚ := fr (C 1) (X + C 1)
def b : Frac ℚ := fr (X) (C 1)
def ys : List (Frac (Frac ℚ)) :=
  [ fr 0 (C 1),
    fr (C a) (C 1),
    fr (C 1) (X * (X + C a)),
    fr (C 1) (X * (X - C b)),
    fr (X + C a) (X - C b),
    fr (X - C b) (X + C a),
    fr (C b * X) (X ^ 2 - C a) ]

def okMul2 (f g : Frac (Frac ℚ)) : Bool := (f * g).1 == RatFn.normalize (f.1 * g.1)
def okAdd2 (f g : Frac (Frac ℚ)) : Bool := (f + g).1 == RatFn.normalize (f.1 + g.1)
def okSub2 (f g : Frac (Frac ℚ)) : Bool := (f - g).1 == RatFn.normalize (f.1 - g.1)

#guard ys.all fun f => ys.all fun g => okMul2 f g
#guard ys.all fun f => ys.all fun g => okAdd2 f g
#guard ys.all fun f => ys.all fun g => okSub2 f g

end Risch.FracHenriciTest
