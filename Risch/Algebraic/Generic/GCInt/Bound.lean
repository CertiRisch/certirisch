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
import Risch.Algebraic.Generic.GCInt.Witnessed

universe u

/-!
# Generic declarations from `Bound`

The declarations of `Risch.GCInt.Bound` (ADR 0032 stage GI4: GI-S5, the bound — orders of an antiderivative) that do
not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that
the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly Module
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp Risch.Hyp.Laurent

lemma order_lmap {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') {f : LaurentSeries K} (hf : f ≠ 0) :
    lmap ρ f ≠ 0 ∧ (lmap ρ f).order = f.order := by
  have hc : (lmap ρ f).coeff f.order ≠ 0 := by
    rw [lmap_coeff, Ne, map_eq_zero_iff ρ ρ.injective]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf
  have hne : lmap ρ f ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := HahnSeries.coeff_order_eq_zero.not.mpr hne
  rw [lmap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at h1
  exact h1 rfl

end Risch.GCInt
