import Risch.DifferentialAlgebra.MonomialExt

/-!
# Diamond checks for `Algebra R (MonomialExt K η)` (ADR 0004, T2 exit)

Record of what holds on Mathlib v4.35.0. The failing checks are wrapped in
`fail_if_success`, so this file breaks (and must be revisited) if they start
to hold.

* `R = K`: the field-restricted instance equals Mathlib's
  `RatFunc.instAlgebraOfPolynomial K K` by `rfl` at default transparency,
  **not** at instance transparency. `Derivation.leibniz` rewrites.
* `R = ℚ`: with `CharZero (MonomialExt K η)`, `DivisionRing.toRatAlgebra`
  is a second `Algebra ℚ` instance, **not** definitionally equal to the
  field-restricted one, even with `with_unfolding_all`; they are equal only
  propositionally (`Subsingleton.elim`). Mathlib's `RatFunc K` has the same
  diamond; instance search finds `DivisionRing.toRatAlgebra` here. At
  `K = ℚ` it finds the high-priority direct instance `instAlgebraBase`,
  which the model's lemmas use (checked below). `Derivation.leibniz`
  rewrites with either.
* Subfields of the model: the general instance has low priority, so
  `Algebra ↥⊥ (MonomialExt ℚ η)` is Mathlib's subfield instance (checked
  below), not `instAlgebra` (which would apply, via `Algebra ↥⊥ ℚ`).
-/

namespace Risch.MonomialExtDiamond.Test

open Polynomial
open scoped Differential

noncomputable section

variable {K : Type} [Field K] (η : K[X])

/-- `R = K`: definitional at default transparency. -/
example : @Eq (Algebra K (RatFunc K)) (MonomialExt.instAlgebra η (R := K))
    (RatFunc.instAlgebraOfPolynomial K K) := rfl

/-- `R = K`: not at instance transparency. -/
example : @Eq (Algebra K (RatFunc K)) (MonomialExt.instAlgebra η (R := K))
    (RatFunc.instAlgebraOfPolynomial K K) := by
  fail_if_success with_reducible_and_instances rfl
  rfl

section Q

variable [CharZero K]

local instance : CharZero (MonomialExt K η) := inferInstanceAs (CharZero (RatFunc K))

/-- At `K = ℚ`, instance search finds the direct instance. -/
example (η : ℚ[X]) : (inferInstance : Algebra ℚ (MonomialExt ℚ η)) =
    MonomialExt.instAlgebraBase η := by
  with_reducible_and_instances rfl

/-- On the subfield `⊥`, instance search finds Mathlib's instance. -/
example (η : ℚ[X]) : (inferInstance : Algebra (⊥ : IntermediateField ℚ (MonomialExt ℚ η))
    (MonomialExt ℚ η)) = (⊥ : IntermediateField ℚ (MonomialExt ℚ η)).instAlgebraSubtypeMem := by
  with_reducible_and_instances rfl

/-- `R = ℚ`: not definitional, even unfolding everything; only propositional. -/
example : @Eq (Algebra ℚ (MonomialExt K η)) (MonomialExt.instAlgebra η (R := ℚ))
    DivisionRing.toRatAlgebra := by
  fail_if_success with_unfolding_all rfl
  exact Subsingleton.elim _ _

/-- The same diamond already exists on Mathlib's `RatFunc K`. -/
example : @Eq (Algebra ℚ (RatFunc K)) (RatFunc.instAlgebraOfPolynomial K ℚ)
    DivisionRing.toRatAlgebra := by
  fail_if_success with_unfolding_all rfl
  exact Subsingleton.elim _ _

end Q

variable [Differential K]

/-- `Derivation.leibniz` rewrites with `algebraMap K`. -/
example (c : K) (x : MonomialExt K η) :
    (algebraMap K (MonomialExt K η) c * x)′ =
      algebraMap K _ c * x′ + x * (algebraMap K (MonomialExt K η) c)′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

/-- `Derivation.leibniz` rewrites with `algebraMap ℚ` ... -/
example [CharZero K] (q : ℚ) (x : MonomialExt K η) :
    (algebraMap ℚ (MonomialExt K η) q * x)′ =
      algebraMap ℚ _ q * x′ + x * (algebraMap ℚ (MonomialExt K η) q)′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

/-- ... also with `DivisionRing.toRatAlgebra` named explicitly. -/
example [CharZero K] (q : ℚ) (x : MonomialExt K η) :
    letI : Algebra ℚ (MonomialExt K η) := DivisionRing.toRatAlgebra
    (algebraMap ℚ (MonomialExt K η) q * x)′ =
      algebraMap ℚ _ q * x′ + x * (algebraMap ℚ (MonomialExt K η) q)′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

end

end Risch.MonomialExtDiamond.Test
