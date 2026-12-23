import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Risch.AlgC.Spec
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.Band
import Risch.GC.Div.Bridge
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4b
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.G4b
import Risch.GC.K.Ideal
import Risch.GC.K.InfLocal
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.RepExt
import Risch.GC.K.Series
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.Valuation
import Risch.JacK.DistRoots
import Risch.JacK.EvAt
import Risch.JacK.F8Spec
import Risch.JacK.Hensel
import Risch.JacK.LamPow
import Risch.JacK.LocalT6
import Risch.JacK.NewtonPoly
import Risch.JacK.RedPoly
import Risch.JacK.ResAlgClosed
import Risch.JacK.Residue
import Risch.JacK.Unram
import Risch.JacK.UnramPair
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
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
import Risch.Algebraic.Generic.Hyp.Laurent

/-!
# Generic declarations from `Chain`

The declarations of `Risch.GC.C4b.Chain` (ADR 0065 C4b: the chain rule into any Laurent field (for Trager's Lemma
[3], p. 49)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use.
They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GC.C4b
open Polynomial Risch.GC CompPoly Risch.Hyp.Laurent
open scoped Differential Risch
section Order
variable {L : Type} [Field L] [CharZero L]

lemma coeff_order_ne {f : LaurentSeries L} (hf : f ≠ 0) : f.coeff f.order ≠ 0 :=
  fun h => hf (HahnSeries.coeff_order_eq_zero.1 h)

lemma coeff_ld_pred {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : (ld f).coeff (f.order - 1) ≠ 0 := by
  rw [Risch.Hyp.Laurent.coeff_derivative, sub_add_cancel]
  exact mul_ne_zero (by exact_mod_cast h0) (coeff_order_ne hf)

lemma ld_ne_zero {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : ld f ≠ 0 := fun h =>
  coeff_ld_pred hf h0 (by rw [h, HahnSeries.coeff_zero])

/-- `ord(f′) = ord f − 1` when `ord f ≠ 0` (characteristic 0). -/
lemma order_ld {f : LaurentSeries L} (hf : f ≠ 0) (h0 : f.order ≠ 0) : (ld f).order = f.order - 1 := by
  have hne := ld_ne_zero hf h0
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (coeff_ld_pred hf h0)) ?_
  by_contra hlt
  push_neg at hlt
  have := coeff_order_ne hne
  rw [Risch.Hyp.Laurent.coeff_derivative] at this
  refine this ?_
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith), mul_zero]

end Order
end Risch.GC.C4b
