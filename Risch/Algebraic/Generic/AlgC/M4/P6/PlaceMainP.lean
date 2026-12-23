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
import Risch.Algebraic.Generic.AlgC.M4.P6.BranchH
import Risch.Algebraic.Generic.AlgC.M4.P6.RamPlace

/-!
# Generic declarations from `PlaceMainP`

The declarations of `Risch.AlgC.M4.P6.PlaceMainP` (ADR 0062 P6 (§2.27.26, A): `placeP` passes `checkPlaceK`
(unramified and ramified places alike)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among
the declarations they use. They live here so that the generic layer (layer 2c) can use them without importing
ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
section Facts
variable {μ : Poly K} [Fact (Irreducible (tp μ))]

lemma cc_aeval (x : PowerSeries (Kμ μ)) (p : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval x p) = Polynomial.aeval (PowerSeries.constantCoeff x) p := by
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  rw [aeval_eq_eval₂_map, cc_eval₂C, Polynomial.eval_map, Polynomial.aeval_def]

end Facts
end Risch.AlgC.M4.P6

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
section Facts

lemma lget_take' {l : List (Poly K)} {L i : ℕ} (hi : i < L) : lget (l.take L) i = lget l i := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, hi]

end Facts
end Risch.AlgC.M4.P6
