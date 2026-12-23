import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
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
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.DivDefs
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.JacK.RedPoly
import Risch.JacK.Residue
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
import Risch.Algebraic.Generic.AlgC.M4.TopDefs

/-!
# Generic declarations from `ReducedTube`

The declarations of `Risch.AlgC.M4.ReducedTube` (ADR 0062: Lemma 6 (the reduced tube), by the local-DVR route (any
characteristic)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they
use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

open Polynomial
namespace Risch.AlgC.M4
open Polynomial

theorem coeff_sum_monomial' {S : Type*} [Semiring S] (s : Finset ℕ) (g : ℕ → S) (n : ℕ) :
    (∑ i ∈ s, monomial i (g i)).coeff n = if n ∈ s then g n else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]; rw [Finset.sum_ite_eq']

end Risch.AlgC.M4

open Polynomial
namespace Risch.AlgC.M4
open Polynomial
variable {k : Type} [Field k]

theorem coeff_dXL' (F : k[X][X]) (i : ℕ) : (dXL F).coeff i = derivative (F.coeff i) := by
  classical
  rw [dXL, coeff_sum_monomial']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end Risch.AlgC.M4
