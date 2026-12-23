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
import Risch.Algebraic.Generic.AlgC.M4.Normality
import Risch.Algebraic.Generic.AlgC.M4.TopDefs

/-!
# Generic declarations from `Chain`

The declarations of `Risch.GC.C3.Chain` (ADR 0065 C3: the chain rule along an expansion (Trager, p. 47)) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GC.C3
open Polynomial Risch.GC CompPoly Risch.AlgC.M4
open scoped Differential Risch
section Series
variable {L : Type} [Field L]

lemma evalSerL_C (Xs Ys : PowerSeries L) (q : L[X]) :
    evalSerL (Polynomial.C q) Xs Ys = Polynomial.aeval Xs q := by
  simp [evalSerL, Polynomial.aeval_def, PowerSeries.algebraMap_eq]

lemma evalSerL_X (Xs Ys : PowerSeries L) : evalSerL (Polynomial.X : L[X][X]) Xs Ys = Ys := by
  simp [evalSerL]

end Series
end Risch.GC.C3

set_option linter.unusedSectionVars false
namespace Risch.GC.C3
open Polynomial Risch.GC CompPoly Risch.AlgC.M4
open scoped Differential Risch
section Series
variable {L : Type} [Field L]
local notation "dS" => PowerSeries.derivative (R := L)

/-- **The chain rule** for power series. -/
theorem deriv_evalSerL (Xs Ys : PowerSeries L) (a : L[X][X]) :
    dS (evalSerL a Xs Ys) = evalSerL (dXL a) Xs Ys * dS Xs + evalSerL (derivative a) Xs Ys * dS Ys := by
  have hmul : ∀ a b : L[X][X], evalSerL (a * b) Xs Ys = evalSerL a Xs Ys * evalSerL b Xs Ys := by
    intro a b; simp [evalSerL]
  have hadd : ∀ a b : L[X][X], evalSerL (a + b) Xs Ys = evalSerL a Xs Ys + evalSerL b Xs Ys := by
    intro a b; simp [evalSerL]
  induction a using Polynomial.induction_on with
  | C q =>
    rw [evalSerL_C, Derivation.map_aeval, dXL_C, evalSerL_C, derivative_C]
    simp [evalSerL, smul_eq_mul]
  | add a b ha hb =>
    rw [hadd, Derivation.map_add, ha, hb, dXL_add', hadd, derivative_add, hadd]; ring
  | monomial k q ih =>
    have hX : dXL (X : L[X][X]) = 0 := by simp [dXL, support_X]
    have e1 : dXL (Polynomial.C q * X ^ k * X) = dXL (Polynomial.C q * X ^ k) * X := by
      rw [dXL_mul, hX, mul_zero, add_zero]
    have e2 : derivative (Polynomial.C q * X ^ k * X) = derivative (Polynomial.C q * X ^ k) * X +
        Polynomial.C q * X ^ k := by
      rw [derivative_mul (f := Polynomial.C q * X ^ k) (g := X), derivative_X, mul_one]
    rw [pow_succ, ← mul_assoc, hmul, Derivation.leibniz, ih, e1, e2]
    simp only [hmul, hadd, evalSerL_X, smul_eq_mul]
    ring

end Series
end Risch.GC.C3
