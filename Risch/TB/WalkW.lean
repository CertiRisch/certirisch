import Risch.TB.Const2b

/-!
# ADR 0055 stage 2b-ii-b: the walk after the first witness generator

The walk's invariant `WInv` over the exponential `C` (in class `cexpAn r`, all germs analytic at `r`)
is kept by a witness generator's visit, whose generator reads the chosen logarithm `lwC C (evW u)`
of its piece's value (`W_pushW`).
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section AfterW

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L}
  {e₀ : ExprK K₀} {s : List L}

end AfterW

end Risch.TB.W0
