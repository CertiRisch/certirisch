import Risch.DifferentialAlgebra.MonomialDerivation
import Mathlib.FieldTheory.RatFunc.IntermediateField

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

/-- The model as a `K`-algebra. High priority: at `K = ℚ` it must win over
`DivisionRing.toRatAlgebra`, because the model's lemmas are stated with it. -/
noncomputable instance (priority := high) instAlgebraBase : Algebra K (MonomialExt K η) :=
  inferInstanceAs (Algebra K (RatFunc K))

/-- The model as an algebra over every field `R` below `K` (for towers of
models). Low priority: Mathlib's own instances must win, for example
`Algebra ↥⊥ (MonomialExt ℚ η)` for the intermediate field `⊥` (which has an
`Algebra ↥⊥ ℚ`). Restricted to fields, so it never fires at `ℤ`. -/
noncomputable instance (priority := low) instAlgebra {R : Type*} [Field R] [Algebra R K] :
    Algebra R (MonomialExt K η) :=
  inferInstanceAs (Algebra R (RatFunc K))

instance {R : Type*} [Field R] [Algebra R K] : IsScalarTower R K (MonomialExt K η) :=
  inferInstanceAs (IsScalarTower R K (RatFunc K))

/-- In characteristic 0, so is the model. `DivisionRing.toRatAlgebra` then
also gives `Algebra ℚ (MonomialExt K η)`; it equals `instAlgebra` only
propositionally (the `RatFunc` diamond; `notes/mathlib-diamond.md`). At
`K = ℚ`, `instAlgebraBase` wins. -/
instance [CharZero K] : CharZero (MonomialExt K η) := inferInstanceAs (CharZero (RatFunc K))

/-- The generator `t`. -/
noncomputable def t {η : K[X]} : MonomialExt K η := (RatFunc.X : RatFunc K)

/-- `t` is transcendental over `K`. -/
theorem transcendental_t : Transcendental K (t : MonomialExt K η) :=
  RatFunc.transcendental_X

/-- `t` generates the model over `K`. -/
theorem adjoin_t : IntermediateField.adjoin K {(t : MonomialExt K η)} = ⊤ :=
  RatFunc.adjoin_X

/-- Evaluating at `t` is the inclusion `K[X] → K(X)`. -/
theorem aeval_t (p : K[X]) :
    aeval (t : MonomialExt K η) p = algebraMap K[X] (RatFunc K) p := by
  change aeval (RatFunc.X : RatFunc K) p = _
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

variable [Differential K]

noncomputable instance : Differential (MonomialExt K η) :=
  ⟨monomialDerivation (algebraMap K[X] (RatFunc K) η)⟩

/-- The derivation of the model extends that of `K`. -/
instance : DifferentialAlgebra K (MonomialExt K η) :=
  ⟨monomialDerivation_algebraMap _⟩

/-- ... and that of every differential field `R` below `K`. -/
instance {R : Type*} [Field R] [Differential R] [Algebra R K] [DifferentialAlgebra R K] :
    DifferentialAlgebra R (MonomialExt K η) where
  deriv_algebraMap r := by
    rw [IsScalarTower.algebraMap_apply R K (MonomialExt K η), deriv_algebraMap,
      deriv_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- **`t′ = η(t)`.** -/
theorem deriv_t : (t : MonomialExt K η)′ = aeval (t : MonomialExt K η) η := by
  rw [aeval_t]
  exact monomialDerivation_X _

/-- `t′ = p(t)` for any `p = η`, stated with an equation so that `η` is never
rewritten inside the type `MonomialExt K η`. -/
theorem deriv_t_of_eq {η p : K[X]} (h : η = p) :
    (t : MonomialExt K η)′ = aeval (t : MonomialExt K η) p := by
  subst h
  exact deriv_t _

/-- Primitive case: if `η = a` (a constant polynomial), `t′ = a`. Stated with
an equation, so that `η` is never rewritten inside the type. -/
theorem deriv_t_of_eq_C {η : K[X]} {a : K} (h : η = Polynomial.C a) :
    (t : MonomialExt K η)′ = algebraMap K (MonomialExt K η) a := by
  subst h
  rw [deriv_t, aeval_C]

/-- Hyperexponential case: if `η = a·X`, `t′ = a·t`. -/
theorem deriv_t_of_eq_C_mul_X {η : K[X]} {a : K} (h : η = Polynomial.C a * X) :
    (t : MonomialExt K η)′ = algebraMap K (MonomialExt K η) a * t := by
  subst h
  rw [deriv_t, map_mul, aeval_C, aeval_X]

end MonomialExt

end Risch
