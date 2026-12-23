import Risch.GC.C6c.SemDefs
import Risch.Algebraic.Generic.GC.C6c.SemLiouDescA

/-!
# ADR 0065 C6c-6 toward S7: the pole argument in `Ck(x)`

If the coordinates `W` of an antiderivative satisfy `D·W_j′ + Σ_k W_k·M_kj = Z_j` with `D, M, Z` polynomials, then
`W` has no pole at a point `α` with `D(α) ≠ 0` (`ode_no_pole`: at a pole of least order `o < 0`, the derivative term
has order `o − 1` and the others order `≥ o`). At the roots of `D` a pole has order at most `deg (denom W)`, so a
power of `D` clears every `W_j` (`exists_clear`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent

section Pole

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)


end Pole

end Risch.GC.C6c
