import Risch.AlgC.M1.P3

/-!
# ADR 0065 GK group 3 (over a field `K`): `pXK` as a Mathlib polynomial

Ported from `Risch/AlgC/M1/P3.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Polynomial

variable {K : Type} [Field K] [DecidableEq K]

lemma toPoly_pX : CPolynomial.toPoly (pXK (K := K)) = X := by rw [pXK, CPolynomial.X_toPoly]

lemma pX_natDegree : (pXK (K := K)).natDegree = 1 := by
  rw [CPolynomial.natDegree_toPoly, toPoly_pX, Polynomial.natDegree_X]

end Risch.GK.M1
