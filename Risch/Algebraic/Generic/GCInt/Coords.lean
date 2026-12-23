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
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Rational.Derivation
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.GCInt.Family
import Risch.Algebraic.Generic.GCInt.Nil
import Risch.Algebraic.Generic.GCInt.PlaceOf

universe u

/-!
# Generic declarations from `Coords`

The declarations of `Risch.GCInt.Coords` (ADR 0032 stage GI4: GI-S5, step C — polynomial coordinates) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma exists_lift_of_NN {f : LaurentSeries Ck} (h : NN f) :
    ∃ F : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck F = f := by
  rcases h with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact exists_coe_of_order_nonneg h

lemma DPlace.φ_aeval_Ck (p : DPlace Ck L) (q : Ck[X]) (z : L) : p.φ (aeval z q) = aeval (p.φ z) q := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext fun c => by rw [RingHom.comp_apply, p.φ_C, C_eq_algebraMap]

lemma NN_aeval_Ck {s : LaurentSeries Ck} (hs : NN s) (q : Ck[X]) : NN (aeval s q) := by
  rw [aeval_def]
  induction q using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact NN_algebraMap a
  | add p q hp hq => rw [eval₂_add]; exact NN_add hp hq
  | monomial k a _ => rw [eval₂_mul, eval₂_C, eval₂_X_pow]; exact NN_mul (NN_algebraMap a) (NN_pow hs _)

end Risch.GCInt
