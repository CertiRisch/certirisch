import Risch.AlgC.M4.P5.Run

/-!
# ADR 0062 P5: the residue-free run on class P (`integrateM40`), honest and negative controls

Integrands computed in sympy (`~/scratch/adr62/p5/forms.py`) as `Σ Gₖ(x)yᵏ/D(x)` with `y′ = −F_x/F_y`.
- **The largest allowed degree** (the lead's condition, §2.25.3): `(xy)′ = y(2x³ − 1)/(x³ − 1)` on the Fermat cubic,
  `K = B + 1 − D = 4 + 1 − 3 = 2`; the solution is the monomial `(1, 1)` (`i + j = K`). **Control:** the same system
  without the monomials of degree `K` is inconsistent.
- Degenerate settings: `g = 0`; `(x²)′` (`K = 2`, the monomial `(2, 0)`); `dx/y²` (first kind, `K = 0`,
  `notElementary`); a pole at the ramified point `(1, 0)` that Hermite absorbs (`(y²/(x − 1))′`, `r = 0`); `den = 0`
  (refused by `integrateM3`'s branch).
- Routing: `1/x` (residues `≠ 0`) does not take the class P branch and is answered with a log block; a
  non-class-P input (`n = 2`) goes to `integrateM3` unchanged.
- `colP` on `y³ + xy + x³ − 1`, whose `M` is not symmetric (mutation Q5), checked against sympy.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
  Risch.AlgC.M4.P5

namespace Risch.AlgC.M4.P5.Tests

def C3 : Curve := ⟨3, [pXK ^ 3 - 1, 0, 0]⟩

def isIntegral {inp : AlgInput} : AlgResult2 inp → Bool
  | .integral a => a.blocks.isEmpty
  | _ => false

def isNotElem {inp : AlgInput} : AlgResult2 inp → Bool
  | .notElementary => true
  | _ => false

def isZeroDen {inp : AlgInput} : AlgResult2 inp → Bool
  | .refused .zeroDenominator => true
  | _ => false

def solOf : LinW → Option (List ℚ)
  | .sol cs => some cs
  | .incons _ => none

/-! ### The largest allowed degree: `∫ (xy)′ = xy`, `K = 2` -/

def iXY : AlgInput := ⟨C3, [0, 2 * pXK ^ 3 - 1], pXK ^ 3 - 1⟩

#guard (classPB iXY.C && iXY.den != 0 && resZeroP iXY)
#guard bndG 3 (hermP iXY.C (gP iXY)).r.c == 4
#guard (hermP iXY.C (gP iXY)).r.d.natDegree == 3
#guard kP iXY == 2
#guard monP 3 (kP iXY) == [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)]
-- the solution is `xy` (the monomial `(1, 1)`, `i + j = K`)
#guard solOf (linP iXY) == some [0, 0, 0, 0, 1, 0]
#guard isIntegral (integrateM40 iXY)
-- `antiP`'s coordinates: `h = 0`, so the `y`-coordinate is `h_d·x` and the others `0`
#guard (hermP iXY.C (gP iXY)).h.c.all (· == 0)
#guard antiNsP iXY [0, 0, 0, 0, 1, 0] 1 == (hermP iXY.C (gP iXY)).h.d * pX
#guard antiNsP iXY [0, 0, 0, 0, 1, 0] 0 == 0
#guard antiNsP iXY [0, 0, 0, 0, 1, 0] 2 == 0

/-- The control: the system on the monomials of degree `≤ K − 1` only. -/
def ctlCols : List (List PQ) :=
  (monP 3 (kP iXY - 1)).map (colP 3 (hermP iXY.C (gP iXY)).r.d (derivP iXY.C))

def ctlSolvable : Bool :=
  match Risch.Linear.solveF (3 * linBound ctlCols (linRhsP iXY)) ctlCols.length
      (linMat 3 (linBound ctlCols (linRhsP iXY)) ctlCols) (linVec 3 (linBound ctlCols (linRhsP iXY)) (linRhsP iXY)) with
  | .inl _ => true
  | .inr _ => false

#guard ctlCols.length == 3
#guard !ctlSolvable

/-! ### Honest inputs -/

-- `y′ = x²y/(x³ − 1)`: `∫ = y`
def iY : AlgInput := ⟨C3, [0, pXK ^ 2], pXK ^ 3 - 1⟩
#guard kP iY == 1
#guard solOf (linP iY) == some [0, 0, 1]
#guard isIntegral (integrateM40 iY)
-- the antiderivative is `y`: coordinates `(0, h_d, 0)/h_d`
#guard antiNsP iY [0, 0, 1] 1 == (hermP iY.C (gP iY)).h.d
#guard antiNsP iY [0, 0, 1] 0 == 0 && antiNsP iY [0, 0, 1] 2 == 0

-- path coverage (§2.25.3): `∫ y′ = y` on the non-vacuity cubic `C0` (`y³ = −f`, `f` with three simple roots, so
-- `derivP`'s `E` is nontrivial); `y′ = y(9x² − 38x − 19)/(3(x + 1)(3x² − 22x + 3))` (sympy)
def C0 : Curve := ⟨3, [ofList [-1, 19 / 3, 19 / 3, -1], 0, 0]⟩
def iC0 : AlgInput := ⟨C0, [0, ofList [-19, -38, 9]], ofList [9, -57, -57, 9]⟩
#guard (classPB iC0.C && iC0.den != 0 && resZeroP iC0)
#guard kP iC0 == 1
#guard solOf (linP iC0) == some [0, 0, 1]
#guard isIntegral (integrateM40 iC0)

/-! ### Degenerate settings -/

-- `g = 0`
def iZero : AlgInput := ⟨C3, [], 1⟩
#guard isIntegral (integrateM40 iZero)
-- `(x²)′ = 2x`: `K = 2`, the monomial `(2, 0)`
def iX2 : AlgInput := ⟨C3, [pC 2 * pXK], 1⟩
#guard kP iX2 == 2
#guard solOf (linP iX2) == some [0, 0, 1, 0, 0, 0]
#guard isIntegral (integrateM40 iX2)
-- `dx/y² = y/(1 − x³)`: first kind, `K = 0`, `notElementary`
def iFirst : AlgInput := ⟨C3, [0, 1], 1 - pXK ^ 3⟩
#guard resZeroP iFirst
#guard kP iFirst == 0
#guard solOf (linP iFirst) == none
#guard isNotElem (integrateM40 iFirst)
-- `(y²/(x − 1))′ = y²(x² − x − 1)/((x³ − 1)(x − 1))`: a pole at the ramified point `(1, 0)`, absorbed by Hermite
def iRam : AlgInput := ⟨C3, [0, 0, pXK ^ 2 - pXK - 1], (pXK ^ 3 - 1) * (pXK - 1)⟩
#guard resZeroP iRam
#guard (hermP iRam.C (gP iRam)).r.c.all (· == 0)
#guard isIntegral (integrateM40 iRam)
-- the antiderivative is `h = y²/(x − 1)`: coordinates `(0, 0, N)/h_d` with `N·(x − 1) = h_d`
#guard antiNsP iRam [0] 2 * (pXK - 1) == (hermP iRam.C (gP iRam)).h.d
#guard antiNsP iRam [0] 0 == 0 && antiNsP iRam [0] 1 == 0
-- and the common denominator is `h_d` (not `1`), of positive degree
#guard (antiP iRam [0]).den == aeltPoly (hermP iRam.C (gP iRam)).h.d
#guard 1 ≤ (hermP iRam.C (gP iRam)).h.d.natDegree
-- `den = 0`: refused by `integrateM3`'s branch
def iDen0 : AlgInput := ⟨C3, [1], 0⟩
#guard isZeroDen (integrateM40 iDen0)

/-! ### Routing -/

-- `1/x`: residues `≠ 0`, not the class P branch
def iInv : AlgInput := ⟨C3, [1], pXK⟩
#guard !resZeroP iInv
#guard !(classPB iInv.C && iInv.den != 0 && resZeroP iInv)
-- `∫ dx/x = log x` is elementary: the run answers with a log block (the class P branch would answer `notElementary`)
#guard match integrateM40 iInv with
  | .integral a => !a.blocks.isEmpty
  | _ => false
-- `n = 2` (`y² = x³ + 1`): not class P
def C2 : Curve := ⟨2, [-(pXK ^ 3 + 1), 0]⟩
#guard !classPB C2

/-! ### `colP` on a curve whose `M` is not symmetric

`y³ + xy + x³ − 1`: `E = 27x⁶ − 50x³ + 27` and, by sympy, `E·y′ = −6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²`.
The column of the monomial `(0, 1)` (with `V = 1`) is these coordinates: row `1` of `M`, not column `1`. -/

def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩
#guard classPB C5
#guard (derivP C5).E == 27 * pXK ^ 6 - 50 * pXK ^ 3 + 27
#guard colP 3 1 (derivP C5) (0, 1) ==
  [-6 * pXK - 6 * pXK ^ 4, 27 * pXK ^ 5 - 25 * pXK ^ 2, -9 - 9 * pXK ^ 3]

end Risch.AlgC.M4.P5.Tests
