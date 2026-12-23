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
import Risch.Algebraic.Generic.GCInt.Complete
import Risch.Algebraic.Generic.GCInt.PlaceOf
import Risch.Algebraic.Generic.GCInt.Witnessed

universe u

/-!
# Generic declarations from `GIS4`

The declarations of `Risch.GCInt.GIS4` (ADR 0032 stage GI3: completeness and GI-S4) that do not depend on ℚ: no ℚ in
their types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer (layer
2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma lsub_algebraMap (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (c : Ck) :
    lsub l hl k hk (algebraMap Ck (LaurentSeries Ck) c) = algebraMap Ck (LaurentSeries Ck) c := by
  rw [← C_eq_algebraMap, HahnSeries.C_apply, lsub_single, mul_zero, zpow_zero, one_mul]

end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp

lemma lmap_single {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') (e : ℤ) (c : K) :
    lmap ρ (HahnSeries.single e c) = HahnSeries.single e (ρ c) := by
  ext n
  rw [lmap_coeff]
  by_cases h : n = e
  · subst h; simp
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]

lemma C_eq_algebraMap' {K : Type*} [Field K] (c : K) :
    HahnSeries.C c = algebraMap K (LaurentSeries K) c := by
  rw [HahnSeries.algebraMap_apply']
  first
  | exact (HahnSeries.ofPowerSeries_C _).symm
  | simp [HahnSeries.ofPowerSeries_C]

lemma lmap_algebraMap {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') (c : K) :
    lmap ρ (algebraMap K (LaurentSeries K) c) = algebraMap K' (LaurentSeries K') (ρ c) := by
  rw [← C_eq_algebraMap', ← C_eq_algebraMap', HahnSeries.C_apply, HahnSeries.C_apply, lmap_single]

end Risch.GCInt

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp
variable {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `lsub(λζ, k)` of `α₀ + c tᵉ`, when `k e = E` and `(λζ)ᵉ c = 1`. -/
lemma lsub_shift_mono (α₀ c l : Ck) (hl : l ≠ 0) (e k E : ℕ) (hk : 0 < k) (hkE : k * e = E)
    (hlc : l ^ e * c = 1) :
    lsub l hl k hk (algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (e : ℤ) c) =
      algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (E : ℤ) 1 := by
  rw [map_add, lsub_algebraMap, lsub_single, zpow_natCast, hlc, ← hkE]
  push_cast; rfl

lemma lsub_inv_mono (c l : Ck) (hl : l ≠ 0) (e k E : ℕ) (hk : 0 < k) (hkE : k * e = E)
    (hlc : l ^ e * c = 1) :
    lsub l hl k hk (HahnSeries.single (e : ℤ) c)⁻¹ = (HahnSeries.single (E : ℤ) (1 : Ck))⁻¹ := by
  rw [map_inv₀, lsub_single, zpow_natCast, hlc, ← hkE]
  push_cast; rfl

end Risch.GCInt
