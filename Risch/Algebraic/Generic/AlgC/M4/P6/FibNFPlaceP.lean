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
import Risch.Algebraic.Generic.AlgC.M4.P6.FibQAuxP
import Risch.Algebraic.Generic.AlgC.M4.P6.SuppAuxP

/-!
# Generic declarations from `FibNFPlaceP`

The declarations of `Risch.AlgC.M4.P6.FibNFPlaceP` (ADR 0062 P6-S1 for `supportP`: the places over `π` of degree `≥
2` pass `checkPlaceK`) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations
they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P6
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.NumField
open Risch.AlgC (IrrCertSystem FactorDeliverable)
section Gen
variable {F₀ E : Type} [Field F₀] [Field E] (σ : F₀ →+* E)

/-- Distinct monic irreducibles share no root. -/
lemma not_root_of_ne {p q : F₀[X]} (hp : Irreducible p) (hq : Irreducible q) (hpm : p.Monic) (hqm : q.Monic)
    (hne : q ≠ p) {η : E} (hη : (p.map σ).eval η = 0) : (q.map σ).eval η ≠ 0 := by
  have hcop : IsCoprime p q := (hp.coprime_iff_not_dvd).2 fun hdvd =>
    hne (eq_of_monic_of_associated hqm hpm (hp.associated_of_dvd hq hdvd).symm)
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (fun r => (r.map σ).eval η) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hη, h0, mul_zero, add_zero,
    Polynomial.map_one, eval_one] at this
  exact zero_ne_one this

/-- **The exact multiplicity**, over a field `F₀` mapped by `σ`. -/
lemma mult_of_factorsσ [CharZero F₀] (f : F₀[X]) (c : F₀) (hc : c ≠ 0) (gs : List (F₀[X] × ℕ))
    (hf : f = Polynomial.C c * (gs.map fun ge => ge.1 ^ ge.2).prod) (hnd : (gs.map (·.1)).Nodup)
    (hgs : ∀ ge ∈ gs, ge.1.Monic ∧ Irreducible ge.1) (gi : F₀[X] × ℕ) (hgi : gi ∈ gs) (η : E)
    (hη : (gi.1.map σ).eval η = 0) :
    (∀ j < gi.2, (taylor η (f.map σ)).coeff j = 0) ∧ (taylor η (f.map σ)).coeff gi.2 ≠ 0 := by
  classical
  have hroot : ∀ ge ∈ gs, (ge.1.map σ).eval η = 0 ↔ ge.1 = gi.1 := by
    intro ge hge
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hη⟩
    by_contra hne
    exact not_root_of_ne σ (hgs gi hgi).2 (hgs ge hge).2 (hgs gi hgi).1 (hgs ge hge).1 hne hη h
  set L := gs.map fun ge => (ge.1.map σ, ge.2) with hL
  obtain ⟨h, hh, hh0⟩ := list_split η L (fun ge hge h0 => by
    obtain ⟨ge', hge', rfl⟩ := List.mem_map.1 hge
    simp only at h0 ⊢
    have hsep : (ge'.1.map σ).Separable := ((hgs ge' hge').2.separable).map
    rw [← Polynomial.coe_aeval_eq_eval] at h0 ⊢
    exact hsep.aeval_derivative_ne_zero h0)
  have hfilt : ((L.filter fun ge => decide (ge.1.eval η = 0)).map (·.2)).sum = gi.2 := by
    rw [hL, List.filter_map, List.map_map]
    have : (gs.filter ((fun ge => decide (ge.1.eval η = 0)) ∘ fun ge : F₀[X] × ℕ => (ge.1.map σ, ge.2))) =
        gs.filter fun y => decide (y.1 = gi.1) :=
      List.filter_congr fun ge hge => by rw [Function.comp_apply, decide_eq_decide]; exact hroot ge hge
    rw [this]
    exact sum_filter_key gs hnd gi hgi
  rw [hfilt] at hh
  refine taylor_split _ (Polynomial.C (σ c) * h) η gi.2 ?_ (by
    rw [eval_mul, eval_C]; exact mul_ne_zero ((map_ne_zero_iff _ σ.injective).2 hc) hh0)
  rw [hf, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map]
  have : ((gs.map fun ge => ge.1 ^ ge.2).map (Polynomial.map σ)) = L.map fun ge => ge.1 ^ ge.2 := by
    rw [hL, List.map_map, List.map_map]
    exact List.map_congr_left fun ge _ => by simp [Polynomial.map_pow]
  rw [List.map_map] at this
  rw [this, hh]; ring

end Gen
end Risch.AlgC.M4.P6
