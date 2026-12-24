import Risch.GK.GCInt.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): a basis element as an input on the same curve

Ported from `Risch/AlgC/M1/RunRem.lean` (ADR 0065 §28.49, route R): the declarations of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness
proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M1

open CompPoly Risch.GC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K]

/-- **G4a. A basis element as an input** on the same curve. -/
def remIn (J : AlgInputK K) (e : BElt K) : AlgInputK K :=
  { J with num := (List.range J.C.n).map fun k => lget e.c k, den := e.d }

variable {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L]

/-- A realization of `J` is one of `remIn J e` (same curve). -/
def _root_.Risch.AlgCK.AlgRealK.toRem {J : AlgInputK K} (R : AlgRealK J Ck L) (e : BElt K) :
    AlgRealK (remIn J e) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

end Risch.GK.M1
