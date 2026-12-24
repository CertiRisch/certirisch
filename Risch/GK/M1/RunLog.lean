import Risch.GK.M1.Anti
import Risch.GK.GCInt.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): a basis element as an answer element

Ported from `Risch/AlgC/M1/RunLog.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K]

/-- A basis element on `powB` as an answer's `AEltK` (`yᵏ` coordinates over `d`). -/
def bAElt (n : ℕ) (e : BElt K) : AEltK K :=
  ⟨(List.range n).map fun k => aeltPoly (lget e.c k), aeltPoly e.d⟩

end Risch.GK.M1
