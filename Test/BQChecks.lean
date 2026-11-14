import Risch.Const.Biquadratic
import Risch.M2I.Run

/-! # ADR 0021 (signed off 2026-11-11, draft v2): Appendix B's tests, verbatim below this header

The checks (B2), the field `ℚ(i, √2)` (B1, B3), ADR 0020's split primes and the reduction (B5),
and the M2-I path test over `ℚ(i, √2)`. Only the header differs from Appendix B
(`~/scratch/adr21/Tests.lean`): the draft was compiled with Appendix A prepended; here the library
file is imported.
-/

namespace Risch.BQTests
open Risch Risch.Tor

/-! ## The checks (B2): non-squares and independence -/

-- honest: ℚ(i, √2), ℚ(i, √3), ℚ(i, √5) (the trig consumer), ℚ(i, √−2) (= ℚ(i, √2))
#guard checkBQ (-1) 2 && checkBQ (-1) 3 && checkBQ (-1) 5 && checkBQ (-1) (-2)
-- honest: ADR 0020's five milestone-2 fields (problems A–E)
#guard checkBQ (-35) (-6) && checkBQ (-35) (-34) && checkBQ (-35) 11 && checkBQ (-6) 10 &&
  checkBQ 6 34
-- rationals with square-free parts and denominators
#guard checkBQ (2/3) (5/7) && checkBQ (-1/2) (3/4)
-- negative: `a` a square (1, 4/9, 0)
#guard !checkBQ 1 2 && !checkBQ (4/9) 2 && !checkBQ 0 2
-- negative: `b` a square (1/4, 0)
#guard !checkBQ (-1) (1/4) && !checkBQ (-1) 0
-- negative: dependent, `a·b` a square: ℚ(√2) = ℚ(√8), ℚ(i) = ℚ(√−4), ℚ(√3) = ℚ(√(1/3)), b = 1/a
#guard !checkBQ 2 8 && !checkBQ (-1) (-4) && !checkBQ 3 (1/3) && !checkBQ (-1) (-1) &&
  !checkBQ (3/4) 3
-- non-canonical encodings: the same field written with a square factor passes
#guard checkBQ (-4) 8 && checkBQ (-9/4) (2/9)
#guard ratNonSquareB (-1) && ratNonSquareB 2 && !ratNonSquareB (9/4) && !ratNonSquareB 0 &&
  ratNonSquareB (2/9) && ratNonSquareB (8/9) && ratNonSquareB (4/3)

/-! ## The field (B1): sanity over `ℚ(i, √2)` -/

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance fb2 : Fact (¬ IsSquare (⟨2, 0⟩ : QF (-1))) := checkBQ_fact_b (by decide +kernel)

abbrev L := BQ (-1) 2
def i' : L := BQ.ωa
def r2 : L := BQ.ωb
#guard i' * i' == -1
#guard r2 * r2 == 2
#guard (i' * r2) * (i' * r2) == -2
#guard i' * r2 == BQ.mk4 0 0 0 1
#guard i' != r2 && i' * r2 != 0 && r2 != 1
/-- `ζ₈ = (1 + i)/√2`, a primitive 8th root of unity (in `ℚ(i, √2)`, not in `ℚ(i)`). -/
def ζ8 : L := (1 + i') / r2
#guard ζ8 ^ 2 == i'
#guard ζ8 ^ 4 == -1
#guard ζ8 ^ 8 == 1
#guard ζ8 != 1 && ζ8 ^ 2 != 1
-- inverses: a nonzero element with all four coordinates nonzero
def w : L := BQ.mk4 1 2 3 (-5)
#guard w * w⁻¹ == 1
#guard w⁻¹ * w == 1
#guard (0 : L)⁻¹ == 0
#guard (w + 1) * (w - 1) == w * w - 1
#guard BQ.coords4 w == ![1, 2, 3, -5]
#guard BQ.coords4 (w * w⁻¹) == ![1, 0, 0, 0]
#guard BQ.coords4 ((3/7 : ℚ) • w) == ![3/7, 6/7, 9/7, -15/7]
#guard ConstCoords.coords ((3/7 : ℚ) * w) == ![3/7, 6/7, 9/7, -15/7]
#guard ConstCoords.dim L == 4
-- `Algebra.IsAlgebraic ℚ (BQ a b)` by ADR 0018's instance (Q8 holds by instance search)
example : Algebra.IsAlgebraic ℚ L := inferInstance

/-! ## Degree-1 primes (B5): ADR 0020's certificate primes -/

#guard checkSplit 29 (-35) (-6) 9 9
#guard checkSplit 71 (-35) (-34) 6 26
#guard checkSplit 79 (-35) 11 26 13
#guard checkSplit 53 (-6) 10 10 13
#guard checkSplit 5 6 34 1 2
-- the other roots
#guard checkSplit 29 (-35) (-6) 20 20 && checkSplit 5 6 34 4 3
-- negative: p = 2; p not prime; p ∣ a; a wrong root; b a non-residue; p ∣ den
#guard !checkSplit 2 (-1) 3 1 1
#guard !checkSplit 9 (-35) (-6) 1 0
-- p = 9 with both roots valid mod 9 (−35 ≡ 1, 13 ≡ 4): only primality rejects it
#guard !checkSplit 9 (-35) 13 1 2
#guard !checkSplit 5 (-35) (-6) 0 2
#guard !checkSplit 29 (-35) (-6) 8 9
#guard !checkSplit 29 (-35) (-6) 9 8
#guard !checkSplit 7 (-1) 2 0 3
#guard !checkSplit 5 (6/5) 34 1 2
-- ℚ(i, √2): 17 splits completely (17 ≡ 1 mod 8); 3 does not (−1 a non-residue)
#guard checkSplit 17 (-1) 2 4 6
#guard !checkSplit 3 (-1) 2 1 1

/-! ## Reduction (B5) -/

#guard pIntBQ 17 w && redBQ 17 4 6 w == (1 + 2 * 4 + 3 * 6 - 5 * 4 * 6 : ZMod 17)
#guard redBQ 17 4 6 (i' - 4) == 0 && redBQ 17 4 6 (r2 - 6) == 0
#guard redBQ 17 4 6 (1 : L) == 1 && redBQ 17 4 6 (0 : L) == 0
-- `p` in a denominator: not `p`-integral (the reduction is then meaningless)
#guard !pIntBQ 17 (BQ.mk4 (1/17) 0 0 0 : L) && !pIntBQ 17 (BQ.mk4 0 0 0 (2/17) : L)
#guard pIntBQ 17 (BQ.mk4 (1/3) 0 0 (2/5) : L)
-- multiplicativity (Q7) on samples
def y : L := BQ.mk4 (2/3) (-1) 5 7
#guard redBQ 17 4 6 (y * w) == redBQ 17 4 6 y * redBQ 17 4 6 w
#guard redBQ 17 4 6 (ζ8 * w) == redBQ 17 4 6 ζ8 * redBQ 17 4 6 w
-- a forged root: with `sa = 5` (5² ≢ −1) multiplicativity fails on `i'·i'`
#guard redBQ 17 5 6 (i' * i') != redBQ 17 5 6 i' * redBQ 17 5 6 i'

/-! ## The M2-I consumer: `integrateK` over `ℚ(i, √2)` (path test; the producer's `G` a stand-in) -/


section M2I
open Risch.M2I
abbrev E := ExprK L
def X : E := .x
def I : E := .cst i'
def R2 : E := .cst r2
def q (r : ℚ) : E := .cst (r : L)
def dv (u v : E) : E := .mul u (.inv v)
def sub (u v : E) : E := .add u (.neg v)
/-- `θ = e^{i√2 x}`; `cos(√2 x) = (θ + θ⁻¹)/2`, `sin(√2 x) = (θ − θ⁻¹)/(2i)`. -/
def θ : E := .exp (.mul (.mul I R2) X)
def θi : E := .exp (.neg (.mul (.mul I R2) X))
def cosE : E := dv (.add θ θi) (q 2)
def sinE : E := dv (sub θ θi) (.mul (q 2) I)
def kind {e G : E} : IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {m}"
-- `∫ cos(√2 x) = sin(√2 x)/√2`
#guard kind (integrateK cosE (dv sinE R2)) == "integral"
-- forged: without the `1/√2`
#guard kind (integrateK cosE sinE) == "refused: the identity G′ = e fails"
-- forged: `√2 ↦ −√2` in `G` only (the conjugate over ℚ(i))
#guard kind (integrateK cosE (dv sinE (.neg R2))) == "refused: the identity G′ = e fails"
-- the κ rule over `L` (report kinds; the run refuses every report): `ζ₈` is a root of unity,
-- found by `rouBound L = 34`
#guard isRootOfUnityB (rouBound L) ζ8 && !isRootOfUnityB (rouBound L) (1 + r2)
end M2I

end Risch.BQTests
