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
import Risch.Algebraic.Generic.GCInt.PlaceOf
import Risch.Algebraic.Generic.Hyp.Explicit
import Risch.Algebraic.Generic.Hyp.Laurent

universe u

/-!
# Generic declarations from `Nil`

The declarations of `Risch.GCInt.Nil` (ADR 0032 stage GI2: no finite residues (Decisions 5), the Laurent-series
part) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live
here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent
variable {Ck : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- No pole: `f = 0` or `ord f ≥ 0`. -/
def NN (f : LaurentSeries Ck) : Prop := f = 0 ∨ 0 ≤ f.order

lemma NN_add {f g : LaurentSeries Ck} (hf : NN f) (hg : NN g) : NN (f + g) := by
  by_cases h : f + g = 0
  · exact Or.inl h
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact Or.inr hf
  exact Or.inr (le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h))

lemma NN_mul {f g : LaurentSeries Ck} (hf : NN f) (hg : NN g) : NN (f * g) := by
  rcases hf with rfl | hf
  · rw [zero_mul]; exact Or.inl rfl
  rcases hg with rfl | hg
  · rw [mul_zero]; exact Or.inl rfl
  by_cases h0 : f = 0
  · rw [h0, zero_mul]; exact Or.inl rfl
  by_cases h1 : g = 0
  · rw [h1, mul_zero]; exact Or.inl rfl
  exact Or.inr (by rw [HahnSeries.order_mul h0 h1]; omega)

lemma NN_algebraMap (c : Ck) : NN (algebraMap Ck (LaurentSeries Ck) c) := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact Or.inl rfl
  · right
    rw [← C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.order_single hc]

lemma NN_pow {s : LaurentSeries Ck} (hs : NN s) (k : ℕ) : NN (s ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← map_one (algebraMap Ck (LaurentSeries Ck))]; exact NN_algebraMap 1
  | succ k ih => rw [pow_succ]; exact NN_mul ih hs

lemma exists_coe_of_order_nonneg {f : LaurentSeries Ck} (h : 0 ≤ f.order) :
    ∃ F : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck F = f := by
  refine ⟨PowerSeries.X ^ f.order.toNat * f.powerSeriesPart, ?_⟩
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, Int.toNat_of_nonneg h]
  exact LaurentSeries.single_order_mul_powerSeriesPart f

lemma NN_coe (F : PowerSeries Ck) : NN (HahnSeries.ofPowerSeries ℤ Ck F) :=
  Or.inr (order_ofPowerSeries_nonneg F)

/-- An element integral over `Ck⟦t⟧` has no pole. -/
lemma NN_of_isIntegral {z : LaurentSeries Ck} (hz : IsIntegral (PowerSeries Ck) z) : NN z := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  rw [LaurentSeries.coe_algebraMap]; exact NN_coe y

lemma res_eq_zero_of_NN {f : LaurentSeries Ck} (h : NN f) : res f = 0 := by
  rcases h with rfl | h
  · rfl
  · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

lemma order_ld_nonneg {s : LaurentSeries Ck} (hs : NN s) (hls : ld s ≠ 0) : 0 ≤ (ld s).order := by
  rcases hs with rfl | hs
  · exact absurd (by rw [ld]; exact map_zero _) hls
  obtain ⟨S, rfl⟩ := exists_coe_of_order_nonneg hs
  rcases NN_coe (PowerSeries.derivative (R := Ck) S) with h | h
  · exact absurd (by rw [ld, derivative_coe]; exact h) hls
  · rwa [ld, derivative_coe]

end Risch.GCInt
