import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Div.G4c
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Rational.Derivation
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.Hyp.Explicit
import Risch.Algebraic.Generic.Hyp.Laurent
import Risch.Algebraic.Generic.Hyp.Places

universe u

/-!
# Generic declarations from `PlaceOf`

The declarations of `Risch.GCInt.PlaceOf` (ADR 0032 stage GI2: a place of `L` from series data) that do not depend
on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic
layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial
open scoped Differential Risch
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent

lemma ld_eq_C_of_ld_eq_zero {C : Type u} [Field C] [CharZero C] {f : LaurentSeries C} (h : ld f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · have := congrArg (fun g => g.coeff (n - 1)) h
    simp only [ld, Laurent.coeff_derivative, HahnSeries.coeff_zero, sub_add_cancel] at this
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (Int.cast_eq_zero.mp h0) hn
    · exact h0

end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial
open scoped Differential Risch
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma IsTransc.ld_ne_zero {s : LaurentSeries Ck} (hs : IsTransc s) : ld s ≠ 0 := by
  intro h
  have e := ld_eq_C_of_ld_eq_zero h
  apply hs (X - Polynomial.C (s.coeff 0)) (X_sub_C_ne_zero _)
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero]
  refine e.trans ?_
  rw [HahnSeries.algebraMap_apply']
  first
  | exact (HahnSeries.ofPowerSeries_C _).symm
  | simp [HahnSeries.ofPowerSeries_C]
  | rfl

lemma C_eq_algebraMap (c : Ck) : HahnSeries.C c = algebraMap Ck (LaurentSeries Ck) c := by
  rw [HahnSeries.algebraMap_apply']
  first
  | exact (HahnSeries.ofPowerSeries_C _).symm
  | simp [HahnSeries.ofPowerSeries_C]

end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial
open scoped Differential Risch
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
section Hensel

lemma ofPowerSeries_shift (α : Ck) :
    HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X) = algebraMap Ck (LaurentSeries Ck) α + T := by
  rw [map_add, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, C_eq_algebraMap]; rfl

end Hensel
end Risch.GCInt
