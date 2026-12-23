import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Algebraic.Generic.Hyp.Units

universe u

/-!
# Generic declarations from `Liouville`

The declarations of `Risch.Hyp.Liouville` (ADR 0011 S3: H5, residue-free Liouville on `y² = P`) that do not depend
on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic
layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial Laurent HahnSeries
open scoped Differential
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]

lemma order_pow' {f : LaurentSeries C} (hf : f ≠ 0) (k : ℕ) : (f ^ k).order = k * f.order := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

lemma order_zpow' {f : LaurentSeries C} (hf : f ≠ 0) (n : ℤ) : (f ^ n).order = n * f.order := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, order_pow' hf]
  · rw [zpow_negSucc, order_inv (pow_ne_zero _ hf), order_pow' hf, Int.negSucc_eq]; push_cast; ring

lemma order_prod' {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries C) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      HahnSeries.order_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end Risch.Hyp
