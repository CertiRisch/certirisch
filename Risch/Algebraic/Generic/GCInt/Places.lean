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
import Risch.Lint.DroppedHyp
import Risch.Rational.Derivation
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver

universe u

/-!
# Generic declarations from `Places`

The declarations of `Risch.GCInt.Places` (ADR 0032 stage GI2: places of a realization from Laurent-series data) that
do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so
that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GCInt
open Risch Risch.GC Polynomial CompPoly
open scoped Differential

/-- Over an algebraically closed field, an integral element lies in the base. -/
lemma mem_range_of_isIntegral_algClosed {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {z : K} (hz : IsIntegral k z) : z ∈ (algebraMap k K).range := by
  have hq : (minpoly k z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly k z).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz)
  have h0 : aeval z (minpoly k z) = 0 := minpoly.aeval k z
  rw [eq_X_add_C_of_degree_eq_one h, hq, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at h0
  exact ⟨-(minpoly k z).coeff 0, by rw [map_neg]; exact h0.symm⟩

end Risch.GCInt
