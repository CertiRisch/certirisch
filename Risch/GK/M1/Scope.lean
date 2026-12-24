import Risch.AlgC.M1.Scope

/-!
# ADR 0065 GK group 3 (over a field `K`): M1-D1's squarefree test

Ported from `Risch/AlgC/M1/Scope.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- **M1-D1.** `T` squarefree over `K`: `gcd(T, T′) = 1` (CompPoly's normalized gcd). -/
def sqfreeQ (T : Poly K) : Bool := (CPolynomial.normXgcd T (CPolynomial.derivative T)).1 == 1

end Risch.GK.M1
