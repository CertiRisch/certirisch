import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Trace.Basic
import Risch.AlgC.Spec
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
import Risch.NumField.Embed
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Run.RootSum
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# Generic declarations from `Avg`

The declarations of `Risch.AlgC.M2.RB.Avg` (ADR 0058 part B, stage B2: the averaging maps `π_ρ`) that do not depend
on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic
layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.AlgC.M2
open Polynomial Module IntermediateField

/-- The average of `v`'s conjugates over `F` is the trace from any finite `M ∋ v`, divided by
`[M : F]`. -/
theorem avg_eq_trace {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    (M : IntermediateField F E) [FiniteDimensional F M] (v : E) (hv : v ∈ M) :
    algebraMap F E (-(minpoly F v).nextCoeff) / ((minpoly F v).natDegree : E) =
      algebraMap F E (Algebra.trace F M ⟨v, hv⟩) / (finrank F M : E) := by
  set x : M := ⟨v, hv⟩
  have hmin : minpoly F x = minpoly F v :=
    (minpoly.algebraMap_eq (algebraMap M E).injective x).symm
  have hint : IsIntegral F x := .of_finite F x
  have htr := trace_eq_finrank_mul_minpoly_nextCoeff (K := F) (L := M) x
  have hfr : finrank F M = finrank F F⟮x⟯ * finrank F⟮x⟯ M := (finrank_mul_finrank F F⟮x⟯ M).symm
  rw [adjoin.finrank hint, hmin] at hfr
  rw [hmin] at htr
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 : (finrank F⟮x⟯ M : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h2 : ((minpoly F v).natDegree : E) ≠ 0 := by
    rw [← hmin]; exact Nat.cast_ne_zero.2 (minpoly.natDegree_pos hint).ne'
  rw [htr, hfr, map_mul, map_natCast, Nat.cast_mul]
  field_simp

end Risch.AlgC.M2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.AlgC.M2
open Polynomial Module IntermediateField
section Span
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-D8 (v1 text). The averaging map `π_ρ`** (semantic). -/
noncomputable def avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)

end Span
end Risch.AlgC.M2
