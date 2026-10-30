import Risch.DifferentialAlgebra.MonomialDerivation

/-!
# The model `K(t)` with `t′ = η(t)` (ADR 0004, D2)

`MonomialExt K η` is `RatFunc K` under a new name, carrying the derivation
`monomialDerivation η(t)`: it extends the derivation of `K` and sends `t` to
`η(t)`. It is a type synonym because the derivation depends on the value `η`
and because `RatFunc K` already has the scoped `instDifferentialRatFunc`; on
a new type, these instances change the meaning of nothing existing.

`Algebra R (MonomialExt K η)` is declared for every **field** `R` with
`Algebra R K`, so that towers of models (`MonomialExt (MonomialExt …) …`)
are algebras over every field below. It is restricted to fields on purpose:
at `R = ℤ` it would compete with `Ring.toIntAlgebra`, which `Differential`
uses, and `Derivation.leibniz` would stop applying (the `Algebra ℤ` diamond,
`notes/mathlib-diamond.md`; ADR 0004 D2).
-/

namespace Risch

open Polynomial
open scoped Differential

/-- `K(t)` with the derivation extending `K`'s and `t′ = η(t)`. -/
def MonomialExt (K : Type*) [Field K] (_η : K[X]) : Type _ := RatFunc K

namespace MonomialExt

variable {K : Type*} [Field K] (η : K[X])

noncomputable instance : Field (MonomialExt K η) := inferInstanceAs (Field (RatFunc K))

noncomputable instance instAlgebra {R : Type*} [Field R] [Algebra R K] :
    Algebra R (MonomialExt K η) :=
  inferInstanceAs (Algebra R (RatFunc K))

instance {R : Type*} [Field R] [Algebra R K] : IsScalarTower R K (MonomialExt K η) :=
  inferInstanceAs (IsScalarTower R K (RatFunc K))

variable [Differential K]

noncomputable instance : Differential (MonomialExt K η) :=
  ⟨monomialDerivation (algebraMap K[X] (RatFunc K) η)⟩

/-- The generator `t`. -/
noncomputable def t {η : K[X]} : MonomialExt K η := (RatFunc.X : RatFunc K)

end MonomialExt

end Risch
