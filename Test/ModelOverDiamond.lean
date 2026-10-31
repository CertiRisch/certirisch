import Risch

/-!
# Regression test: the `Algebra ℚ (MO ℚ n)` diamond (review P2–P3 M-1)

`Risch.instAlgebraMO : Algebra C (MO C n)` (the constants `C` inside the model) is a global
instance, signed off under the ADR 0003 §4 policy: at `C = ℚ` it overlaps Mathlib's
`algebraRat` (`DivisionRing.toRatAlgebra`), and the two agree only propositionally.
These tests pin the search result, the failure of definitional agreement, and the
propositional agreement of `algebraMap` and `smul`. See `notes/mathlib-diamond.md`.
-/

namespace Risch.ModelOverDiamondTest

open Risch

/-- `CharZero (MO ℚ n)`, needed to name `algebraRat`. -/
theorem charZero_MO (n : ℕ) : CharZero (MO ℚ n) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (MO ℚ n)).injective

/-! Instance search picks `instAlgebraMO`, also on `Model n`. -/
example (n : ℕ) : (inferInstance : Algebra ℚ (MO ℚ n)) = instAlgebraMO ℚ n := by
  with_reducible_and_instances rfl
example (n : ℕ) : (inferInstance : Algebra ℚ (Model n)) = instAlgebraMO ℚ n := by
  with_reducible_and_instances rfl

/-! The two instances are not definitionally equal (the diamond). -/
example : True := by
  have : CharZero (MO ℚ 0) := charZero_MO 0
  fail_if_success
    have : instAlgebraMO ℚ 0 = (DivisionRing.toRatAlgebra : Algebra ℚ (MO ℚ 0)) := rfl
  fail_if_success
    have : instAlgebraMO ℚ 0 = (DivisionRing.toRatAlgebra : Algebra ℚ (MO ℚ 0)) := by
      with_reducible_and_instances rfl
  fail_if_success
    have : ∀ (q : ℚ) (y : MO ℚ 0),
        @HSMul.hSMul ℚ (MO ℚ 0) (MO ℚ 0) (@instHSMul _ _ (instAlgebraMO ℚ 0).toSMul) q y =
        @HSMul.hSMul ℚ (MO ℚ 0) (MO ℚ 0)
          (@instHSMul _ _ (DivisionRing.toRatAlgebra : Algebra ℚ (MO ℚ 0)).toSMul) q y :=
      fun _ _ => rfl
  trivial

/-! Propositional agreement, for every level. -/
theorem instAlgebraMO_eq_algebraRat (n : ℕ) :
    letI := charZero_MO n
    instAlgebraMO ℚ n = (DivisionRing.toRatAlgebra : Algebra ℚ (MO ℚ n)) :=
  Subsingleton.elim _ _

theorem algebraMap_MO_rat (n : ℕ) (q : ℚ) :
    letI := charZero_MO n
    @algebraMap ℚ (MO ℚ n) _ _ (instAlgebraMO ℚ n) q =
      @algebraMap ℚ (MO ℚ n) _ _ DivisionRing.toRatAlgebra q := by
  let _ := charZero_MO n
  simp only [eq_ratCast]

theorem algebraMap_MO_rat_eq_cast (n : ℕ) (q : ℚ) : algebraMap ℚ (MO ℚ n) q = (q : MO ℚ n) :=
  eq_ratCast _ q

theorem smul_MO_rat (n : ℕ) (q : ℚ) (y : MO ℚ n) :
    letI := charZero_MO n
    @HSMul.hSMul ℚ (MO ℚ n) (MO ℚ n) (@instHSMul _ _ (instAlgebraMO ℚ n).toSMul) q y =
      @HSMul.hSMul ℚ (MO ℚ n) (MO ℚ n)
      (@instHSMul _ _ (DivisionRing.toRatAlgebra : Algebra ℚ (MO ℚ n)).toSMul) q y := by
  let _ := charZero_MO n
  exact congrArg (fun A : Algebra ℚ (MO ℚ n) => @HSMul.hSMul _ _ _ (@instHSMul _ _ A.toSMul) q y)
    (instAlgebraMO_eq_algebraRat n)

/-! On `Model n`, `toModel` sends `ℚ`-casts to `ℚ`-casts and to `algebraMap` (review L-2). -/
example (n : ℕ) (q : ℚ) : toModel n (q : Lvl n) = (q : Model n) := map_ratCast _ q
example (n : ℕ) (q : ℚ) : toModel n (q : Lvl n) = algebraMap ℚ (Model n) q := by
  rw [map_ratCast, eq_ratCast]

end Risch.ModelOverDiamondTest
