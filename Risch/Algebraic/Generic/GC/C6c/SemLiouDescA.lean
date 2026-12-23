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
import Risch.Algebraic.Generic.GC.C4b.Chain
import Risch.Algebraic.Generic.Hyp.Bound
import Risch.Algebraic.Generic.Hyp.Explicit
import Risch.Algebraic.Generic.Hyp.Laurent
import Risch.Algebraic.Generic.Hyp.Places
import Risch.Algebraic.Generic.Hyp.Units

/-!
# Generic declarations from `SemLiouDescA`

The declarations of `Risch.GC.C6c.SemLiouDescA` (ADR 0065 C6c-6 toward S7: the pole argument in `Ck(x)`) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent
section Pole
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- The expansion at `x = α`. -/
noncomputable abbrev Eat (α : Ck) : RatFunc Ck →+* LaurentSeries Ck := Hyp.expand _ (isTransc_shift α)

lemma le_orderTop_sum {ι : Type*} (t : Finset ι) (f : ι → LaurentSeries Ck) (k : WithTop ℤ)
    (h : ∀ i ∈ t, k ≤ (f i).orderTop) : k ≤ (∑ i ∈ t, f i).orderTop := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact le_top
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) HahnSeries.min_orderTop_le_orderTop_add

end Pole
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent
section Pole
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)

lemma Eat_poly_coeff (α : Ck) (p : Ck[X]) (d : ℕ) : (Eat α (ιC p)).coeff (d : ℤ) = (taylor α p).coeff d := by
  rw [Eat, expand_shift_poly, kap_eq, HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]

lemma order_Eat_poly_le (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : (Eat α (ιC p)).order ≤ p.natDegree := by
  have ht : taylor α p ≠ 0 := fun h0 => hp ((taylor_injective α) (h0.trans (map_zero _).symm))
  have hc : (Eat α (ιC p)).coeff ((taylor α p).natDegree : ℤ) ≠ 0 := by
    rw [Eat_poly_coeff]; exact leadingCoeff_ne_zero.2 ht
  have := HahnSeries.order_le_of_coeff_ne_zero hc
  rwa [natDegree_taylor] at this

lemma Eat_poly_ne_zero (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : Eat α (ιC p) ≠ 0 :=
  (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective Ck)).2 hp)

lemma order_Eat_poly_nonneg (α : Ck) {p : Ck[X]} (hp : p ≠ 0) : 0 ≤ (Eat α (ιC p)).order := by
  rcases order_expand_shift_poly_nonneg α (q := p) with h | h
  · exact absurd h (Eat_poly_ne_zero α hp)
  · exact h

lemma orderTop_Eat_poly_nonneg (α : Ck) (p : Ck[X]) : (0 : WithTop ℤ) ≤ (Eat α (ιC p)).orderTop := by
  by_cases hp : p = 0
  · rw [hp, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (Eat_poly_ne_zero α hp)]
    exact_mod_cast order_Eat_poly_nonneg α hp

lemma order_Eat_poly_eq_zero (α : Ck) {p : Ck[X]} (hp : p.eval α ≠ 0) : (Eat α (ιC p)).order = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (order_Eat_poly_nonneg α hp0)
  have := Eat_poly_coeff α p 0
  rw [Nat.cast_zero] at this
  rw [this, taylor_coeff_zero]; exact hp

lemma one_le_order_Eat_poly (α : Ck) {p : Ck[X]} (hp0 : p ≠ 0) (hp : p.eval α = 0) :
    1 ≤ (Eat α (ιC p)).order := by
  have h0 := order_Eat_poly_nonneg α hp0
  rcases h0.lt_or_eq with h | h
  · omega
  · exfalso
    have hc : (Eat α (ιC p)).coeff (Eat α (ιC p)).order ≠ 0 :=
      fun h' => Eat_poly_ne_zero α hp0 (HahnSeries.coeff_order_eq_zero.1 h')
    rw [← h] at hc
    have := Eat_poly_coeff α p 0
    rw [Nat.cast_zero] at this
    rw [this, taylor_coeff_zero] at hc
    exact hc hp

end Pole
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent
section Pole
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma order_inv_laurent {y : LaurentSeries Ck} (hy : y ≠ 0) : (y⁻¹).order = -y.order := by
  have h := HahnSeries.order_mul hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, HahnSeries.order_one] at h
  omega

end Pole
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Risch.GC.C6c
open Polynomial Risch Risch.Hyp Risch.Hyp.Laurent
section Pole
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
local notation "ιC" => algebraMap Ck[X] (RatFunc Ck)

/-- At any point, a pole of `W` has order at most `deg (denom W)`. -/
lemma neg_natDegree_le_order_Eat (α : Ck) {W : RatFunc Ck} (hW : W ≠ 0) :
    -(W.denom.natDegree : ℤ) ≤ (Eat α W).order := by
  have hn : W.num ≠ 0 := fun h => hW (RatFunc.num_eq_zero_iff.1 h)
  have hd := RatFunc.denom_ne_zero W
  have hWe : Eat α W = Eat α (ιC W.num) / Eat α (ιC W.denom) := by rw [← map_div₀, RatFunc.num_div_denom]
  rw [hWe, div_eq_mul_inv,
    HahnSeries.order_mul (Eat_poly_ne_zero α hn) (inv_ne_zero (Eat_poly_ne_zero α hd)),
    order_inv_laurent (Eat_poly_ne_zero α hd)]
  have h1 := order_Eat_poly_nonneg α hn
  have h2 := order_Eat_poly_le α hd
  omega

/-- **The pole argument.** -/
lemma ode_no_pole {n : ℕ} (W : Fin n → RatFunc Ck) (Dp : Ck[X]) (M : Fin n → Fin n → Ck[X]) (Z : Fin n → Ck[X])
    (h : ∀ j, ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) = ιC (Z j)) (α : Ck) (hα : Dp.eval α ≠ 0) :
    ∀ j, W j ≠ 0 → 0 ≤ (Eat α (W j)).order := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1, hneg⟩ := hcon
  set S := Finset.univ.filter fun j => W j ≠ 0 with hS
  have hj1S : j1 ∈ S := by simp [hS, hj1]
  obtain ⟨j0, hj0S, hmin⟩ := S.exists_min_image (fun j => (Eat α (W j)).order) ⟨j1, hj1S⟩
  have hW0 : W j0 ≠ 0 := (Finset.mem_filter.1 hj0S).2
  set o := (Eat α (W j0)).order with ho_def
  have ho : o < 0 := lt_of_le_of_lt (hmin j1 hj1S) hneg
  have hEW : Eat α (W j0) ≠ 0 := (_root_.map_ne_zero _).2 hW0
  have hk : ∀ k, (o : WithTop ℤ) ≤ (Eat α (W k)).orderTop := fun k => by
    by_cases hWk : W k = 0
    · rw [hWk, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).2 hWk)]
      exact_mod_cast hmin k (by simp [hS, hWk])
  have heq := congrArg (Eat α) (h j0)
  rw [map_add, map_mul, map_sum] at heq
  simp only [map_mul] at heq
  have hld : Eat α (ratDeriv (W j0)) = ld (Eat α (W j0)) := by
    rw [Eat, ld_expand, ld_shift, mul_one]
  rw [hld] at heq
  have hlo : (ld (Eat α (W j0))).order = o - 1 := C4b.order_ld hEW (by omega)
  have hlne : ld (Eat α (W j0)) ≠ 0 := C4b.ld_ne_zero hEW (by omega)
  have hDp0 : Dp ≠ 0 := by rintro rfl; simp at hα
  have hD := order_Eat_poly_eq_zero α hα
  have hDne := Eat_poly_ne_zero α hDp0
  have hT1 : (Eat α (ιC Dp) * ld (Eat α (W j0))).orderTop = ((o - 1 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hDne hlne), HahnSeries.order_mul hDne hlne, hD,
      hlo, zero_add]
  have hT2 : (o : WithTop ℤ) ≤ (∑ k, Eat α (W k) * Eat α (ιC (M k j0))).orderTop := by
    refine le_orderTop_sum _ _ _ fun k _ => ?_
    rw [HahnSeries.orderTop_mul]
    calc (o : WithTop ℤ) = (o : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add (hk k) (orderTop_Eat_poly_nonneg α _)
  have hT3 := orderTop_Eat_poly_nonneg α (Z j0)
  have hsub : Eat α (ιC Dp) * ld (Eat α (W j0)) =
      Eat α (ιC (Z j0)) + -(∑ k, Eat α (W k) * Eat α (ιC (M k j0))) := by
    rw [← sub_eq_add_neg, ← heq]; ring
  have hR : (o : WithTop ℤ) ≤ (Eat α (ιC (Z j0)) + -(∑ k, Eat α (W k) * Eat α (ιC (M k j0)))).orderTop := by
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · exact le_trans (by exact_mod_cast ho.le) hT3
    · rw [HahnSeries.orderTop_neg]; exact hT2
  rw [← hsub, hT1] at hR
  have : o ≤ o - 1 := by exact_mod_cast hR
  omega

/-- **A power of `D` clears the coordinates.** -/
lemma exists_clear {n : ℕ} (W : Fin n → RatFunc Ck) (Dp : Ck[X]) (hDp : Dp ≠ 0) (M : Fin n → Fin n → Ck[X])
    (Z : Fin n → Ck[X]) (h : ∀ j, ιC Dp * ratDeriv (W j) + ∑ k, W k * ιC (M k j) = ιC (Z j)) :
    ∃ N : ℕ, ∀ j, ∃ P : Ck[X], ιC (Dp ^ N) * W j = ιC P := by
  refine ⟨∑ j, (W j).denom.natDegree, fun j => ?_⟩
  set N := ∑ j, (W j).denom.natDegree
  refine poly_of_no_finite_poles _ fun α hne => ?_
  have hWj : W j ≠ 0 := right_ne_zero_of_mul hne
  have hDN : Dp ^ N ≠ 0 := pow_ne_zero _ hDp
  change 0 ≤ (Eat α (ιC (Dp ^ N) * W j)).order
  rw [map_mul, HahnSeries.order_mul (Eat_poly_ne_zero α hDN) ((_root_.map_ne_zero _).2 hWj)]
  by_cases hα : Dp.eval α = 0
  · have h1 : (N : ℤ) ≤ (Eat α (ιC (Dp ^ N))).order := by
      rw [map_pow, map_pow, HahnSeries.order_pow]
      have := one_le_order_Eat_poly α hDp hα
      rw [nsmul_eq_mul]
      nlinarith
    have h2 := neg_natDegree_le_order_Eat α hWj
    have h3 : ((W j).denom.natDegree : ℤ) ≤ N := by
      exact_mod_cast Finset.single_le_sum (f := fun j => (W j).denom.natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  · have h1 := order_Eat_poly_nonneg α hDN
    have h2 := ode_no_pole W Dp M Z h α hα j hWj
    omega

end Pole
end Risch.GC.C6c
