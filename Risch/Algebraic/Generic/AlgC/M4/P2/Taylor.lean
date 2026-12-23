import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Risch.AlgC.Spec
import Risch.Build.Embed
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.Exp.Spec.BaseLevelSpec
import Risch.Fac.Instances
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
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.PlaceInv
import Risch.GC.Places.Valuation
import Risch.GCRoute.Bridge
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
import Risch.JacK.UnramLift
import Risch.JacK.UnramPair
import Risch.K0.DivToK
import Risch.K0.G5Compat
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NLM.PsiX
import Risch.NLM.Reduced
import Risch.NatFindImpl
import Risch.NonVac.Algebraic
import Risch.NumField.Complete
import Risch.NumField.Embed
import Risch.NumField.Field
import Risch.NumField.RootModFast
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.HermiteReduce
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.NoInternalError
import Risch.Rational.RothsteinTrager
import Risch.Rational.SubresPRS
import Risch.Run.RootSum
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.G5.K.Defs

/-!
# Generic declarations from `Taylor`

The declarations of `Risch.AlgC.M4.P2.Taylor` (ADR 0062 P2, I10: the Taylor matrix, computable (§2.22)) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P2
open Polynomial Risch.GC.K CompPoly
open Risch.GC (pXK pCK Curve)
variable {K : Type} [Field K] [DecidableEq K]

/-- The constant `c`, to `N` terms. -/
def sConstK (N : ℕ) (c : K) : List K := (List.range N).map fun k => if k = 0 then c else 0

/-- Sum, to `N` terms. -/
def sAddK (N : ℕ) (a b : List K) : List K := (List.range N).map fun k => sgetK a k + sgetK b k

/-- Scalar multiple, to `N` terms. -/
def sScaleK (N : ℕ) (c : K) (a : List K) : List K := (List.range N).map fun k => c * sgetK a k

/-- Power, to `N` terms. -/
def sPowK (N : ℕ) (a : List K) : ℕ → List K
  | 0 => sConstK N 1
  | m + 1 => sMulK N (sPowK N a m) a

/-- `q(a)` for `q ∈ K[x]`, to `N` terms. -/
def sPolyK (N : ℕ) (q : Poly K) (a : List K) : List K :=
  (List.range (q.natDegree + 1)).foldl (fun acc i => sAddK N acc (sScaleK N (q.coeff i) (sPowK N a i)))
    (sConstK N 0)

/-- `F(xs, ys)` to `N` terms, `F = bivL cs`. -/
def sBivK (N : ℕ) (cs : List (Poly K)) (xs ys : List K) : List K :=
  (List.range cs.length).foldl (fun acc i => sAddK N acc (sMulK N (sPolyK N (cs.getD i 0) xs) (sPowK N ys i)))
    (sConstK N 0)

/-- `x_A + s`, as a list. -/
def xsK (xA : K) : List K := [xA, 1]

/-- The coefficients of `∂_y` of `bivL cs`. -/
def csD (cs : List (Poly K)) : List (Poly K) :=
  (List.range (cs.length - 1)).map fun (i : ℕ) => pCK (((i : ℕ) : K) + 1) * cs.getD (i + 1) 0

end Risch.AlgC.M4.P2
