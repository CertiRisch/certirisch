/-! ## Tests (draft): executable `#guard`s, and statements proved from the statements above -/

namespace Risch.Analytic.AC4.Tests

open Risch.Analytic.AC4 Risch.GC Risch.AlgC Risch.Sturm CompPoly

private def pX : PQ := CPolynomial.X
private def c (q : ℚ) : PQ := CPolynomial.C q

/-- ADR 0068 §15.5's `C5`: `y³ + x·y + x³ − 1`. -/
def C5 : Curve := ⟨3, [pX ^ 3 - 1, pX, 0]⟩
/-- Its Bézout pair (ADR 0068 §15.5, from sympy): `A·f + B·f_y = 27x⁶ − 50x³ + 27` (as checked below). -/
def w5 : SepWit := ⟨[c 27 * pX ^ 3 - c 27, c (-18) * pX], [c 4 * pX ^ 2, -(c 9 * pX ^ 3 - c 9), c 6 * pX]⟩
def D5 : PQ := c 27 * pX ^ 6 - c 50 * pX ^ 3 + c 27

-- the honest witness is accepted and gives exactly D5
#guard checkSep C5 w5 = some D5
-- the zero witness is refused (`A·f + B·f_y = 0`)
#guard checkSep C5 ⟨[], []⟩ = none
-- forgery (non-canonical zero): `A = [0]` gives a list of zero coefficients: refused (`D ≠ 0` required)
#guard checkSep C5 ⟨[0], []⟩ = none
-- forgery: `A = 1, B = 0` gives `f`, not a polynomial in `x` alone: refused
#guard checkSep C5 ⟨[1], []⟩ = none
-- forgery: `y² = x` (not separable at `x = 0`) with `A = −1, B = y/2`: `D = x`, accepted, and the gaps exclude `0`
def Csq : Curve := ⟨2, [-pX, 0]⟩
#guard checkSep Csq ⟨[-1], [0, c (1/2)]⟩ = some pX
-- the gaps of `x(x² − 2)`: four (−∞, −√2), (−√2, 0), (0, √2), (√2, ∞)
#guard (gapsOf (isolate (pX * (pX ^ 2 - c 2)))).length = 4
-- samples: each is strictly between the neighbouring roots of `x(x − 1)(x + 1)` (rational roots: point cells)
#guard (gapsOf (isolate (pX * (pX - 1) * (pX + 1)))).map Gap.sample = [-2, -1/2, 1/2, 2]
-- with irrational roots (open cells around `±√2`): `−5/2 < −√2 < −3/8 < 0 < 3/8 < √2 < 5/2`
#guard (gapsOf (isolate (pX * (pX ^ 2 - c 2)))).map Gap.sample = [-5/2, -3/8, 3/8, 5/2]
-- an input on `C5` with `den = x − 3`: two gaps (`D5 > 0` has no real root; `den` adds `3`)
def inpT : AlgInput := ⟨C5, [1], pX - c 3⟩
#guard ((ac4Gaps inpT w5).map (·.2.length)) = some 2
-- `den = 0`: refused
def inp0 : AlgInput := ⟨C5, [1], 0⟩
#guard (ac4Gaps inp0 w5).isNone
-- a polynomial with no real root has one gap, `ℝ`
#guard gapsOf (isolate (pX ^ 2 + 1)) = [⟨none, none⟩]

end Risch.Analytic.AC4.Tests
