import Risch.GC.DetGE
import Risch.G5.Defs

/-!
# ADR 0062 §2.26.2 (signed off 2026-12-10): `detGE` and `resGE`, against Laplace and by hand

Kept apart from `Test/Adr62P4Speed.lean` (the end-to-end test) so that the mutation harness can inline
`Risch/GC/DetGE.lean` (this file imports nothing downstream of it).
- `detGE` against the Laplace determinant `Risch.G5.detQ`: a pivot below row `0` (the sign), a zero first column, a
  singular matrix with a nonzero first column, a second-step pivot, sizes `0`, `1`, `3`, `4`; and over `ZMod 7`.
- `resGE` on coefficient functions, both argument orders and unequal block sizes (values from sympy):
  `Res(x² − 1, x − 2) = 3`, `Res(x − 2, x² − 1) = 3`, `Res(x² + 1, x) = 1`, `Res(x − 1, x² + 1) = 2`.
-/

open Risch.GC

namespace Risch.GC.DetGETests

/-! ### `detGE` against the Laplace determinant -/

def mPiv : List (List ℚ) := [[0, 1, 2], [3, 4, 5], [6, 7, 9]]
#guard detGE 3 mPiv == -3
#guard detGE 3 mPiv == Risch.G5.detQ mPiv
def mPiv4 : List (List ℚ) := [[0, 1, 0, 2], [0, 3, 1, 0], [2, 0, 1, 1], [1, 1, 1, 1]]
#guard detGE 4 mPiv4 == Risch.G5.detQ mPiv4
#guard detGE 4 mPiv4 != 0
-- the first column is zero
def mCol0 : List (List ℚ) := [[0, 1, 2], [0, 4, 5], [0, 7, 9]]
#guard detGE 3 mCol0 == 0
-- singular, with a nonzero first column
def mSing : List (List ℚ) := [[1, 2, 3], [2, 4, 6], [1, 0, 1]]
#guard detGE 3 mSing == 0 && Risch.G5.detQ mSing == 0
-- a nonsingular matrix whose elimination needs a pivot below row `0` at the second step
def mPiv2 : List (List ℚ) := [[1, 1, 2], [1, 1, 5], [2, 3, 1]]
#guard detGE 3 mPiv2 == Risch.G5.detQ mPiv2
#guard detGE 3 mPiv2 == -3
#guard detGE 1 ([[5]] : List (List ℚ)) == 5
#guard detGE 0 ([] : List (List ℚ)) == 1
-- over `ZMod 7`
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
#guard detGE 3 ([[0, 1, 2], [3, 4, 5], [6, 0, 2]] : List (List (ZMod 7))) == 4

/-! ### `resGE` on coefficient functions -/

def cf (l : List ℚ) : ℕ → ℚ := fun i => l.getD i 0
#guard resGE (cf [-1, 0, 1]) (cf [-2, 1]) 2 1 == 3
#guard resGE (cf [-2, 1]) (cf [-1, 0, 1]) 1 2 == 3
#guard resGE (cf [1, 0, 1]) (cf [0, 1]) 2 1 == 1
#guard resGE (cf [-1, 1]) (cf [1, 0, 1]) 1 2 == 2

end Risch.GC.DetGETests
