import Risch.AlgC.M4.P4.ResFin
import Risch.GK.GCInt.Defs

/-!
# ADR 0065 GK group 4 (over a field `K`): P4-D0 `gP`, the integrand on the power basis

Ported from `Risch/AlgC/M4/P4/ResFin.lean` (ADR 0065 §28.49, route R): `gP` (the only declaration of the file in
class C's run that is specific to `ℚ`), over `AlgInputK K`; same body. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M4.P4

open Risch.GC Risch.GK.GCInt Risch.AlgCK

variable {K : Type} [Field K] [DecidableEq K]

/-- **P4-D0.** The integrand on the power basis: the numerator reduced modulo `F`. -/
def gP (inp : AlgInputK K) : BElt K := ⟨yreduce inp.C.n inp.C.low inp.num, inp.den⟩

end Risch.GK.M4.P4
