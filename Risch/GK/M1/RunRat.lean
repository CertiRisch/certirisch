import Risch.GK.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): `cvalK` of a constant

Ported from `Risch/AlgC/M1/RunRat.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Risch.AlgCK

variable {K : Type} [Field K] [DecidableEq K] {Ck : Type} [Field Ck] [Algebra K Ck]

lemma cval_pC (ρ : Ck) (a : K) : cvalK ρ (pCK a) = algebraMap K Ck a := by
  simp [cvalK, pCK, CPolynomial.C_toPoly]

end Risch.GK.M1
