import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.NumberTheory.Padics.PadicNumbers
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
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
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
import Risch.Fac.Defs
import Risch.Fac.FactorQ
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
import Risch.GC.K.PrinComplete
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.PlaceInv
import Risch.GC.Places.Valuation
import Risch.GCRoute.Bridge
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
import Risch.K0.DivToK
import Risch.K0.G5Compat
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Lint.DroppedHyp
import Risch.Monomial.AnyConstants
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NLM.PsiX
import Risch.NLM.Reduced
import Risch.NonVac.Algebraic
import Risch.NumField.Complete
import Risch.NumField.Embed
import Risch.NumField.Field
import Risch.Rational.Complete
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.HermiteReduce
import Risch.Rational.IntegrateSound
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.NoInternalError
import Risch.Rational.RothsteinTrager
import Risch.Rational.SubresPRS
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.AlgC.M1.ResFin

/-!
# Generic declarations from `DescentFin`

The declarations of `Risch.AlgC.M1.DescentFin` (ADR 0054 stage M1g-b: M1-S25's descent at a finite place) that do
not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that
the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential
namespace Risch.AlgC.M1
section Coeff0
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma nn_C (c : Ck) : (0 : WithTop ℤ) ≤ (HahnSeries.C c : LaurentSeries Ck).orderTop ∧
    (HahnSeries.C c : LaurentSeries Ck).coeff 0 = c :=
  ⟨orderTop_C _, by rw [HahnSeries.C_apply, HahnSeries.coeff_single]; simp⟩

end Coeff0
end Risch.AlgC.M1

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential
namespace Risch.AlgC.M1

lemma order_pos_of {Ck : Type} [Field Ck] {f : LaurentSeries Ck} (hf : f ≠ 0)
    (h0 : (0 : WithTop ℤ) ≤ f.orderTop) (hc : f.coeff 0 = 0) : 1 ≤ f.order := by
  have h1 : 0 ≤ f.order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h0; exact_mod_cast h0
  by_contra h
  have h2 : f.order = 0 := by omega
  exact hf (HahnSeries.coeff_order_eq_zero.1 (by rw [h2]; exact hc))

end Risch.AlgC.M1
