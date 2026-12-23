import CompPoly.Univariate.Lagrange
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.KummerDedekind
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
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.HahnSeries.Binomial
import Mathlib.RingTheory.HahnSeries.HEval
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Norm.Defs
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
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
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
import Risch.GC.CheckMap
import Risch.GC.Defs
import Risch.GC.DetGE
import Risch.GC.Div.Band
import Risch.GC.Div.Bridge
import Risch.GC.Div.Data
import Risch.GC.Div.Defs
import Risch.GC.Div.G3a
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4b
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.Irreducible
import Risch.GC.K.Band
import Risch.GC.K.BaseChange
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.Elem
import Risch.GC.K.Expansion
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
import Risch.GC.K.SepCert
import Risch.GC.K.SepRead
import Risch.GC.K.Series
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.PlaceInv
import Risch.GC.Places.Valuation
import Risch.GC.R2Accept
import Risch.GC.R2AcceptStep
import Risch.GC.R2Decide
import Risch.GC.R2InfFacts
import Risch.GC.R2Prod
import Risch.GC.R2RefuseSound
import Risch.GC.R2Stop
import Risch.GC.R2Total
import Risch.GCRoute.Bridge
import Risch.GK.BC.B2
import Risch.GK.BC.BCMap
import Risch.GK.BC.BCSupp
import Risch.GK.BC.Bases
import Risch.GK.BC.CheckBC
import Risch.GK.BC.Descent
import Risch.GK.BC.DivBC
import Risch.GK.BC.ExpBC
import Risch.GK.BC.FacsX
import Risch.GK.BC.FibreBC3
import Risch.GK.BC.LocalBC
import Risch.GK.BC.LocalC
import Risch.GK.BC.PlaceOver
import Risch.GK.BC.RatC6a
import Risch.GK.BC.ResDivKSep
import Risch.GK.BC.ResDivStruct
import Risch.GK.BC.SepP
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
import Risch.Run.GcdWitSpec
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
import Risch.Algebraic.Generic.GC.C6c.SemRes1
import Risch.Algebraic.Generic.GCInt.Family
import Risch.Algebraic.Generic.GCInt.Witnessed

/-!
# Generic declarations from `SemRes2`

The declarations of `Risch.GC.C6c.SemRes2` (ADR 0065 C6c-6 (C6-4) over ℚ: a listed place's reading is `res_p/e` at
every `DPlace` over it) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations
they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch

lemma lmap_ne_zero {K R : Type*} [Field K] [Field R] (ρ : K →+* R) {f : LaurentSeries K} (hf : f ≠ 0) :
    lmap ρ f ≠ 0 := by
  intro h
  apply coeff_order_ne hf
  have := congrArg (fun g : LaurentSeries R => g.coeff f.order) h
  simp only [lmap_coeff, HahnSeries.coeff_zero] at this
  exact (map_eq_zero_iff ρ ρ.injective).1 this

lemma order_lmap {K R : Type*} [Field K] [Field R] (ρ : K →+* R) {f : LaurentSeries K} (hf : f ≠ 0) :
    (lmap ρ f).order = f.order := by
  have hne := lmap_ne_zero ρ hf
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
  · rw [lmap_coeff]; exact (map_ne_zero_iff ρ ρ.injective).2 (coeff_order_ne hf)
  · have h1 : ((f.order : ℤ) : WithTop ℤ) ≤ (lmap ρ f).orderTop := ot_of_coeff fun n hn => by
      rw [lmap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hn, map_zero]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
    exact_mod_cast h1

end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent HahnSeries
open scoped Differential Risch
section Real
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `p₂` through `lmap ρ ∘ Ψ`, where `Ψ` sees `V` exactly, is related to `V` with index `1`. -/
lemma relV_through {F K : Type} [Field F] [Field K] {E : F →+* L} {V : Valuation F (WithZero (Multiplicative ℤ))}
    {Ψ : F →+* LaurentSeries K} (hΨ : ∀ a, a ≠ 0 → (Ψ a).orderTop = ((-(V a).log : ℤ) : WithTop ℤ))
    (ρ : K →+* Ck) {p₂ : DPlace Ck L} (hp₂ : p₂.φ.comp E = (lmap ρ).comp Ψ) : RelV E V p₂ 1 := by
  refine ⟨le_rfl, fun a j ha hv => ?_⟩
  have h1 : p₂.φ (E a) = lmap ρ (Ψ a) := RingHom.congr_fun hp₂ a
  have hΨ0 : Ψ a ≠ 0 := (_root_.map_ne_zero _).2 ha
  rw [h1, order_lmap ρ hΨ0]
  have h2 := hΨ a ha
  rw [hv, WithZero.log_exp, neg_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hΨ0] at h2
  rw [Nat.cast_one, one_mul]; exact_mod_cast h2

end Real
end Risch.GC.C6c
