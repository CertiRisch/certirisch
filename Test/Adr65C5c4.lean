import Risch.GC.C5c.LeftInv

/-! ADR 0065 C5c-4 tests (§19.26.3, §19.27): `leftInvPK`'s guards (L6's adversarial instances and the mutation table's
forgeries), and L6 on a concrete matrix. `R5`: the prime 5 (no `Realizes` needed for these Boolean checks). -/

open Risch.GC.K

namespace Adr65C5c4Test

def R5 : DegOnePrime ℚ := ⟨5, fun q => q.den % 5 != 0, fun q => (q.num : ZMod 5) * (q.den : ZMod 5)⁻¹⟩
def M2 : List (List ℚ) := [[1, 2], [0, 1]]
def L2 : List (List ℚ) := [[1, -2], [0, 1]]
def M1 : List (List ℚ) := M2.map (·.take 1)

#guard leftInvPK R5 L2 M2 2 = true
#guard leftInvPK R5 (L2.take 1) M1 1 = true
#guard leftInvPK R5 (L2.take 3) (M2.map (·.take 3)) 3 = false
#guard leftInvPK R5 [] M1 1 = false
#guard leftInvPK R5 [[0, 0]] M1 1 = false
#guard leftInvPK R5 [[5, -2]] M1 1 = false
#guard leftInvPK R5 [[1/5, 0]] M1 1 = false
#guard leftInvPK R5 [[1, 0]] [[1], [5]] 1 = true
#guard leftInvPK R5 [[1/5, 0]] [[5], [5]] 1 = false
-- rule-9b forgeries added after the first mutation run (survivors M1, M2, M4, M7, M8, M9, M11)
#guard leftInvPK R5 (L2 ++ [[0, 0]]) M2 2 = false   -- an extra row (M1, M11)
#guard leftInvPK R5 [[1]] M1 1 = false              -- a short row: `zip` would truncate (M2)
#guard leftInvPK R5 [[5]] [[1/5]] 1 = false         -- `M` not integral, though `L·M = 1` (M4)
#guard leftInvPK R5 [[6]] [[1]] 1 = true            -- `6·1 − 1 ≡ 0 mod 5` but `≠ 0` (pZero, not `= 0`)
#guard leftInvPK R5 [[2]] [[1]] 1 = false           -- `2·1 − 1` integral but not `≡ 0` (M7)
#guard leftInvPK R5 [[1, 0], [0, 1]] M2 2 = false   -- column 1 wrong (`(L·M)₀₁ = 2`) (M8)
#guard leftInvPK R5 [[1, -2], [0, 2]] M2 2 = false  -- row 1 wrong (`(L·M)₁₁ = 2`) (M9)

end Adr65C5c4Test
