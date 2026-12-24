import Risch.AlgC.M1.ResZero

/-!
# ADR 0065 GK group 3 (over a field `K`): the monomial test of the residue-free branch

Ported from `Risch/AlgC/M1/ResZero.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- `P` is a nonzero monomial `c·Zᵏ` (all lower coefficients vanish). -/
def isMonoZ (P : Poly K) : Bool := P != 0 && (List.range P.natDegree).all fun i => P.coeff i == 0

end Risch.GK.M1
