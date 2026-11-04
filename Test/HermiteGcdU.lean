import Risch

/-!
# Hermite reduction over `ℚ(x)` with unscaled gcds (v0.5 review M-1)

The reviewer's reproducer: `hermiteReduceM` on `1/((t − x)(t² + x)(t³ − 2))` in `ℚ(x)(log x)`
ran for more than 300 s while `yun` and `specialPart` used CompPoly's `gcdMonic` (scaled
remainders; one `gcdMonic d d′` alone ran for more than 10 minutes). With `gcdU` it takes about
4 s. Timed in `scripts/run_tests.py` (budget 120 s), so a regression to a scaled gcd fails the
suite.

The denominator is squarefree and normal (`D = d/dt` with `Dt = 1/x`), so the answer is
`g = 0`, `h = f`, `r = 0`. **Controls:** a repeated factor gives a nonzero `g`; the same shape
with rational coefficients, `(t − 1)(t² + 3)(t³ − 2)`, gives the same split.
-/

namespace Risch.Test.HermiteGcdU

open Risch Risch.Run

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
def η : Poly (Lvl 0) := CompPoly.CPolynomial.C (T0.D x / x)
instance : Differential (Lvl 0) := ⟨T0.D⟩

def f : Lvl 1 := 1 / ((t - X) * (t ^ 2 + X) * (t ^ 3 - 2))
def ghr := RatFn.hermiteReduceM η f.1

#guard ghr.1.num == 0
#guard ghr.2.1.den.natDegree == 6 && ghr.2.1.num == f.1.num && ghr.2.1.den == f.1.den
#guard ghr.2.2.num == 0
-- controls
def fr : Lvl 1 := 1 / ((t - 1) * (t ^ 2 + 3) * (t ^ 3 - 2))
#guard (RatFn.hermiteReduceM η fr.1).1.num == 0
#guard (RatFn.hermiteReduceM η fr.1).2.1.den.natDegree == 6
def f2 : Lvl 1 := 1 / ((t - X) ^ 2 * (t ^ 2 + X))
#guard (RatFn.hermiteReduceM η f2.1).1.num != 0

end Risch.Test.HermiteGcdU
