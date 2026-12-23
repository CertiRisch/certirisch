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
import Risch.Algebraic.Generic.Hyp.Explicit

universe u

/-!
# Generic declarations from `ResInf`

The declarations of `Risch.Hyp.ResInf` (ADR 0011 S2: `resInfQ` is the residue at infinity) that do not depend on ℚ:
no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer
(layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial
section Even
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

lemma T_inv_pow_eq (k : ℕ) : (T⁻¹ : LaurentSeries C) ^ k = HahnSeries.single (-(k : ℤ)) 1 := by
  have hTi : (T⁻¹ : LaurentSeries C) = HahnSeries.single (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [T, HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  rw [hTi, HahnSeries.single_pow, one_pow]
  congr 1
  simp

end Even
end Risch.Hyp
