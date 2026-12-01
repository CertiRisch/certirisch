import Risch.S2b.Int
import Risch.TB.Instance

/-!
# ADR 0051 (S2b), stage S2b-A: Part A's tests

Moved from the signed-off draft (`notes/decisions/0051-draft/v3.4/TestsA_body.lean`): the degenerate
settings of Part A, run mechanically (the reader on transcendental constants; `noPosIntRootK` on zero,
constant and parametric polynomials).
-/

/-! # ADR 0051 v1, Part A tests (degenerate settings, run mechanically; appended to DraftA) -/

namespace Risch.S2b.TestsA
open Risch Risch.S2 Risch.FF

abbrev F1 := FQ 0
/-- the parameter `c₀`, transcendental over ℚ -/
def c0 : F1 := FQ.fvar 0 0
def P (cs : List F1) : Poly F1 := CompPoly.CPolynomial.ofArray cs.toArray

-- the reader, transcendental constants: rationals read, the parameter not, non-canonical encodings read
#guard spanToRat (3/2 : F1) == some (3/2)
#guard spanToRat (0 : F1) == some 0
#guard spanToRat (-7 : F1) == some (-7)
#guard spanToRat c0 == none
#guard spanToRat (c0 - c0 + 2) == some 2          -- non-canonical: c₀ − c₀ + 2
#guard spanToRat (c0 / c0) == some 1               -- non-canonical: c₀ / c₀
#guard spanToRat (c0 + 1) == none
#guard spanToRat (1 / c0) == none
-- today's reader on the K₀ path (`dumToRat`) reads nothing: the completeness loss this replaces
#guard (@Risch.Run.ToRat.toRat? F1 (dumToRat F1) (3 : F1)) == none

-- the spike's counterexample: residue `c₀` (`g = z − c₀`): no positive integer root
#guard noPosIntRootK (P [-c0, 1]) == true
-- an integer residue: `z − 3` has the root 3
#guard noPosIntRootK (P [-3, 1]) == false
-- a negative or a non-integer residue
#guard noPosIntRootK (P [2, 1]) == true
#guard noPosIntRootK (P [-1/2, 1]) == true
-- the product `(z − c₀)(z − 2)` has the root 2 (one coordinate polynomial vanishes at 2, all must)
#guard noPosIntRootK (P [2 * c0, -c0 - 2, 1]) == false
-- `(z − c₀)(z − c₀ − 1)`: no rational root at all
#guard noPosIntRootK (P [c0 * (c0 + 1), -2 * c0 - 1, 1]) == true
-- degenerate witnesses: zero, a nonzero constant, a repeated factor, a non-canonical leading zero
#guard noPosIntRootK (P []) == false
#guard noPosIntRootK (P [0]) == false
#guard noPosIntRootK (P [5]) == true
#guard noPosIntRootK (P [c0]) == true
#guard noPosIntRootK (P [4, -4, 1]) == false        -- (z − 2)²
#guard noPosIntRootK (P [-3, 1, c0 - c0]) == false   -- trailing zero coefficient
-- conservativity at ℚ on the same polynomials (A-S3b)
#guard noPosIntRootK (CompPoly.CPolynomial.ofArray #[(-3 : ℚ), 1]) ==
  Risch.Exp.noPosIntRootX (CompPoly.CPolynomial.ofArray #[(-3 : ℚ), 1])
#guard noPosIntRootK (CompPoly.CPolynomial.ofArray #[(2 : ℚ), 1]) ==
  Risch.Exp.noPosIntRootX (CompPoly.CPolynomial.ofArray #[(2 : ℚ), 1])

-- M5: `z` (root 0 only) and `z·(z − c₀)` have no positive integer root
#guard noPosIntRootK (P [0, 1]) == true
#guard noPosIntRootK (P [0, -c0, 1]) == true
-- M6: `(z − 2) + c₀·(z − 3)`: one coordinate vanishes at 2, the other at 3, none at both
#guard noPosIntRootK (P [-2 - 3 * c0, 1 + c0]) == true
-- dependent coefficients: frame basis {1, c₀}, coordinates `1 − z²/4` (zero at 2) and `z`
#guard noPosIntRootK (P [1, c0, -1/4]) == true

/-- An adversarial frame (rule 9b): `ℚ` with width 2 and `frame x = (0, x)`, a lawful `ConstSpan`
whose first coordinate is always `0`. -/
def QZ : Type := ℚ
instance : Field QZ := inferInstanceAs (Field ℚ)
instance : DecidableEq QZ := inferInstanceAs (DecidableEq ℚ)
instance : CharZero QZ := inferInstanceAs (CharZero ℚ)
instance : ConstSpan QZ where
  width _ := 2
  frame _ x := ![0, (show ℚ from x)]
  frame_lin F c := by
    funext i
    fin_cases i
    · simp
    · show (∑ j, ((Rat.cast (c j) : QZ) * F.get j : QZ) : ℚ) =
          (∑ j, c j • (![0, (show ℚ from F.get j)] : Fin 2 → ℚ)) 1
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => rfl
  frame_inj F c h := by
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Pi.zero_apply] at h1
    exact h1
#guard spanToRat (3 : QZ) == some 3
#guard spanToRat (0 : QZ) == some 0
end Risch.S2b.TestsA
