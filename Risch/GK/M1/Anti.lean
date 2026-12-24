import Risch.GK.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): answer coordinates from polynomials in `x`

Ported from `Risch/AlgC/M1/Anti.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Risch.AlgCK
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

/-- A polynomial in `x` as an `AEltK` coordinate (constant coefficients in `K[z]`). -/
def aeltPoly (p : Poly K) : List (Poly K) := (List.range (p.natDegree + 1)).map fun i => pCK (p.coeff i)

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra K L] [Algebra Ck L]
  [CharZero L]

/-- `vx` as a ring hom. -/
noncomputable def vxHom (R : AlgRealK inp Ck L) : Poly K →+* L :=
  (Polynomial.eval₂RingHom (algebraMap K L) R.x).comp (CPolynomial.ringEquiv (R := K)).toRingHom

lemma vxHom_apply (R : AlgRealK inp Ck L) (p : Poly K) : vxHom R p = (CPolynomial.toPoly p).eval₂ (algebraMap K L) R.x :=
  rfl

end Risch.GK.M1
