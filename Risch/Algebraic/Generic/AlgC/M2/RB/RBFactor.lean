import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.EuclideanDomain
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
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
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
import Risch.GC.K.Pad
import Risch.GC.K.Place
import Risch.GC.K.PlaceInv
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.Rep
import Risch.GC.K.RepExt
import Risch.GC.K.SepRead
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
import Risch.Algebraic.Generic.AlgC.M2.RB.Run2
import Risch.Algebraic.Generic.G5.Defs

/-!
# Generic declarations from `RBFactor`

The declarations of `Risch.AlgC.M2.RB.RBFactor` (ADR 0058 part B, B5 (for M2-S1): one coordinate's log argument
carries its residues) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations
they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.NumField
set_option linter.unusedSectionVars false

lemma foldl_gcd_dvd (l : List ℤ) : ∀ g0 : ℕ, ((l.foldl (fun g a => Nat.gcd g a.natAbs) g0 : ℕ) : ℤ) ∣ g0 ∧
    ∀ a ∈ l, ((l.foldl (fun g a => Nat.gcd g a.natAbs) g0 : ℕ) : ℤ) ∣ a := by
  induction l with
  | nil => intro g0; simp
  | cons b l ih =>
    intro g0
    obtain ⟨h1, h2⟩ := ih (Nat.gcd g0 b.natAbs)
    refine ⟨h1.trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1.trans (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _))
    · exact h2 a ha

lemma scaleOf_dvd (m : Mults) (a : ℤ) (ha : a ∈ m.fin.flatten ++ m.inf) : (scaleOf m : ℤ) ∣ a := by
  unfold scaleOf
  split_ifs with h0
  · exact one_dvd _
  · exact (foldl_gcd_dvd _ 0).2 a ha

lemma scaleM_divMults (m : Mults) : Risch.G5.scaleM (scaleOf m) (divMults (scaleOf m) m) = m := by
  have hd := scaleOf_dvd m
  rcases m with ⟨fin, inf⟩
  simp only [Risch.G5.scaleM, divMults, List.map_map, Mults.mk.injEq]
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← List.map_id fin]
    refine List.map_congr_left fun row hrow => ?_
    simp only [Function.comp_apply, List.map_map, id]
    conv_rhs => rw [← List.map_id row]
    refine List.map_congr_left fun a ha => ?_
    exact Int.mul_ediv_cancel' (hd a (List.mem_append_left _ (List.mem_flatten.2 ⟨row, hrow, ha⟩)))
  · conv_rhs => rw [← List.map_id inf]
    refine List.map_congr_left fun a ha => ?_
    exact Int.mul_ediv_cancel' (hd a (List.mem_append_right _ ha))

lemma scaleOf_pos (m : Mults) : 0 < scaleOf m := by
  unfold scaleOf; split_ifs with h <;> omega

end Risch.AlgC.M2
