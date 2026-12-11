import Risch.AlgC.M4.P7.RemP

/-!
# ADR 0062 P7-D6′ `remP`: the two sanity tests of §2.28.27, with negative controls

On the non-superelliptic class P curve `C5 : y³ + xy + x³ − 1` (P5's tests; `superF C5 = none`):
1. **`y′` against sympy.** `remP`'s `y′ = yDerNumP/det M_{F_y}` equals P5's sympy value
   `E·y′ = −6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²`, `E = 27x⁶ − 50x³ + 27` (cross-multiplied).
2. **The remainder against a direct computation.** With `g = 0`, `c = 1`, `a = y` (`u = y`, `δ = 1`):
   `g − c·a′/a = −y′/y = F_x/(F_y·y) = (y + 3x²)/(3y³ + xy)`. So `remP`'s value `r = (Σ rₖyᵏ)/r_d` satisfies
   `(Σ rₖyᵏ)·(3y³ + xy) ≡ r_d·(y + 3x²) (mod F)`. This uses plain bivariate products and `yreduce`, not the
   adjugates. A richer `ldP`: `a = (x + y)/(x + 1)`, checked as `(Σ ℓₖyᵏ)·(x + y)(x + 1) ≡ ℓ_d·((x + y)′(x + 1) −
   (x + y))` with `(x + y)′ = 1 + y′`.
3. **`c = 0` gives `g`.** Coordinate by coordinate, `rₖ·g_d = gₖ·r_d`.

Negative controls: the remainder with `c = 2` fails test 2's identity for `c = 1`; a perturbed `y′` fails test 1;
`c = 1` fails test 3's identity.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
  Risch.AlgC.M4.P7

namespace Risch.AlgC.M4.P7.RemPTests

def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
#guard classPB C5
#guard (Risch.G5.superF C5).isNone

/-- Product of `Σ aᵢyⁱ` and `Σ bⱼyʲ` (coefficient lists over `ℚ[x]`). -/
def bmulT (a b : List PQ) : List PQ :=
  (List.range (a.length + b.length - 1)).map fun k => ((List.range (k + 1)).map fun i => lget a i * lget b (k - i)).sum

/-- Reduction mod `F`. -/
def red5 (u : List PQ) : List PQ := yreduce 3 C5.low u

/-! ### 1. `y′` against sympy -/

def Esym : PQ := 27 * pXK ^ 6 - 50 * pXK ^ 3 + 27
def yNumSym : List PQ := [-6 * pXK - 6 * pXK ^ 4, 27 * pXK ^ 5 - 25 * pXK ^ 2, -9 - 9 * pXK ^ 3]

/-- `yDerNumP/Dy = num/E`, coordinatewise cross-multiplied. -/
def yPrimeAgrees (num : List PQ) (E : PQ) : Bool :=
  (List.range 3).all fun k => lget (yDerNumP C5) k * E == lget num k * invDenP C5 (fyP C5)

#guard invDenP C5 (fyP C5) != 0
#guard yPrimeAgrees yNumSym Esym
-- negative control: a perturbed `y′`
#guard !yPrimeAgrees [-6 * pXK - 6 * pXK ^ 4, 27 * pXK ^ 5 - 25 * pXK ^ 2, -9 - 8 * pXK ^ 3] Esym

/-! ### 2. The remainder against a direct computation -/

/-- `g = 0`. -/
def inp0 : AlgInput := ⟨C5, [], 1⟩
def s0 : Risch.GC.K.WSuppK ℚ Unit := ⟨[], default⟩
/-- `u = y`, `δ = 1`. -/
def pcY : PCert := ⟨[0, 1, 0], [], [], []⟩

#guard piPow (s0.fins.map (·.π)) pcY.aexp == 1

/-- `(Σ rₖyᵏ)·(3y³ + xy) ≡ r_d·c·(y + 3x²) (mod F)`. -/
def remAgrees (r : BElt) (c : ℚ) : Bool :=
  red5 (bmulT r.c [0, pXK, 0, 3]) == red5 ((([3 * pXK ^ 2, 1] : List PQ)).map fun q => pC c * r.d * q)

#guard (remP inp0 s0 pcY 1).d != 0
#guard remAgrees (remP inp0 s0 pcY 1) 1
-- negative control: the remainder for `c = 2` does not satisfy the `c = 1` identity
#guard !remAgrees (remP inp0 s0 pcY 2) 1
#guard remAgrees (remP inp0 s0 pcY 2) 2

/-- A richer `ldP`: `a = (x + y)/(x + 1)`, with `(x + y)′ = 1 + y′ = (Dy + yDerNum)/Dy`. Check
`(Σ ℓₖyᵏ)·(x + y)(x + 1)·Dy ≡ ℓ_d·(((x + 1)·(Dy + yDerNum)) − Dy·(x + y)) (mod F)`. -/
def ldAgrees (ℓ : BElt) : Bool :=
  let Dy := invDenP C5 (fyP C5)
  let xy : List PQ := [pXK, 1]
  let num : List PQ := ladd ((List.range 3).map fun k => (pXK + 1) * (lget (yDerNumP C5) k + if k = 0 then Dy else 0))
    (xy.map fun q => -(Dy * q))
  red5 (bmulT ℓ.c (bmulT xy [Dy * (pXK + 1)])) == red5 (num.map fun q => ℓ.d * q)

#guard (ldP C5 [pXK, 1, 0] (pXK + 1)).d != 0
#guard ldAgrees (ldP C5 [pXK, 1, 0] (pXK + 1))
-- negative control: `a = (x + y)/(x + 2)` does not satisfy the identity for `δ = x + 1`
#guard !ldAgrees (ldP C5 [pXK, 1, 0] (pXK + 2))
-- coordinates past `n` are ignored (`truncP`): `u = [x, 1, 0, 5]` is read as `x + y`
#guard (ldP C5 [pXK, 1, 0, 5] (pXK + 1)).c == (ldP C5 [pXK, 1, 0] (pXK + 1)).c &&
  (ldP C5 [pXK, 1, 0, 5] (pXK + 1)).d == (ldP C5 [pXK, 1, 0] (pXK + 1)).d

/-! ### 3. `c = 0` gives `g` -/

/-- A nonzero `g = (y² + x)/(x² + 1)`. -/
def inpG : AlgInput := ⟨C5, [pXK, 0, 1], pXK ^ 2 + 1⟩

def sameValue (r g : BElt) : Bool :=
  (List.range 3).all fun k => lget r.c k * g.d == lget g.c k * r.d

#guard sameValue (remP inpG s0 pcY 0) (gP inpG)
-- a numerator with a `y³` term (`gP` reduces it mod `F`; `y³ = 1 − x³ − xy`)
def inpL : AlgInput := ⟨C5, [0, 0, 0, 1], 1⟩
#guard (gP inpL).c == [1 - pXK ^ 3, -pXK, 0] && (gP inpL).d == 1
#guard sameValue (remP inpL s0 pcY 0) (gP inpL)
-- negative control: `c = 1` changes the value
#guard !sameValue (remP inpG s0 pcY 1) (gP inpG)

end Risch.AlgC.M4.P7.RemPTests
