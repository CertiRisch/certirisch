import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.List.Sublists
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HahnSeries.Binomial
import Mathlib.RingTheory.HahnSeries.HEval
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Risch.AlgC.Interfaces
import Risch.AlgC.Spec
import Risch.Build.Embed
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.Exp.Spec.BaseLevelSpec
import Risch.Fac.Defs
import Risch.Fac.FactorQ
import Risch.Fac.Instances
import Risch.Fac.ZCertComplete
import Risch.GC.Defs
import Risch.GC.Div.Band
import Risch.GC.Div.Bridge
import Risch.GC.Div.Defs
import Risch.GC.Div.G3a
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4b
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.Band
import Risch.GC.K.BaseChange
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.Fibre
import Risch.GC.K.G3a
import Risch.GC.K.G3b
import Risch.GC.K.G4a
import Risch.GC.K.G4b
import Risch.GC.K.Ideal
import Risch.GC.K.InfBand
import Risch.GC.K.InfLocal
import Risch.GC.K.Maximal
import Risch.GC.K.OrderGlue
import Risch.GC.K.Pad
import Risch.GC.K.Place
import Risch.GC.K.PlaceInv
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.Rep
import Risch.GC.K.RepExt
import Risch.GC.K.SepRead
import Risch.GC.K.Series
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.PlaceInv
import Risch.GC.Places.Valuation
import Risch.GCRoute.Bridge
import Risch.GK.BC.B2
import Risch.GK.BC.BCMap
import Risch.GK.BC.Bases
import Risch.GK.BC.CheckBC
import Risch.GK.BC.Descent
import Risch.GK.BC.DivBC
import Risch.GK.BC.ExpBC
import Risch.GK.BC.LocalBC
import Risch.GK.BC.PlaceOver
import Risch.GK.BC.ResDivKSep
import Risch.GK.BC.SuppOk
import Risch.GK.BC.Under
import Risch.JacK.Defs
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
import Risch.K0.CompatGC
import Risch.K0.CompatPl
import Risch.K0.DivToK
import Risch.K0.G5Compat
import Risch.Linear.Arr
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Lint.DroppedHyp
import Risch.Monomial.AnyConstants
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NLM.PsiX
import Risch.NLM.Reduced
import Risch.NatFindImpl
import Risch.NonVac.Algebraic
import Risch.NumField.Complete
import Risch.NumField.Embed
import Risch.NumField.Field
import Risch.NumField.FieldDefs
import Risch.NumField.Realizes
import Risch.NumField.RootModFast
import Risch.NumField.Schur
import Risch.NumField.ServiceNF
import Risch.NumField.ServiceProofs
import Risch.Rational.Complete
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.HermiteReduce
import Risch.Rational.IntegrateSound
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.NoInternalError
import Risch.Rational.RatFn
import Risch.Rational.RothsteinTrager
import Risch.Rational.Squarefree
import Risch.Rational.SubresPRS
import Risch.Rational.YunComplete
import Risch.Run.RischSound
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
# Generic declarations from `FibQAuxP`

The declarations of `Risch.AlgC.M4.P6.FibQAuxP` (ADR 0062 P6-S1 for `supportP`: bridges for the fibres over `ℚ`)
that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here
so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

/-- Keys of a duplicate-free list: the filter by a key sums to its value. -/
lemma sum_filter_key {α : Type*} [DecidableEq α] (L : List (α × ℕ)) (hnd : (L.map (·.1)).Nodup) (x : α × ℕ)
    (hx : x ∈ L) : ((L.filter fun y => decide (y.1 = x.1)).map (·.2)).sum = x.2 := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
      have : L.filter (fun y' => decide (y'.1 = x.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht h
        exact hnd.1 (by rw [← of_decide_eq_true h]; exact List.mem_map.2 ⟨t, ht, rfl⟩)
      rw [this]; simp
    · have hne : z.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hx

end Risch.AlgC.M4.P6
