import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Risch.GC.Defs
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
import Risch.GC.K.PrinComplete
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.Valuation
import Risch.GCRoute.Bridge
import Risch.JacK.DistRoots
import Risch.JacK.EvAt
import Risch.JacK.Hensel
import Risch.JacK.RedPoly
import Risch.JacK.Residue
import Risch.K0.DivToK
import Risch.K0.G5Compat
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NLM.PsiX
import Risch.NLM.Reduced
import Risch.NonVac.Algebraic
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.HermiteReduce
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.NoInternalError
import Risch.Rational.RothsteinTrager
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# Generic declarations from `ResFin`

The declarations of `Risch.AlgC.M1.ResFin` (ADR 0054 stage P5 (M1⁰): residues at finite places (for M1-S13⁰)) that
do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so
that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

namespace Risch.AlgC.M1
open Risch Risch.Hyp Polynomial Laurent HahnSeries
section Laurent
variable {C : Type} [Field C]
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := C)

lemma orderTop_C (c : C) : (0 : WithTop ℤ) ≤ (Cc c).orderTop := by
  rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le

lemma one_le_orderTop_sub_C {x : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    ((1 : ℤ) : WithTop ℤ) ≤ (x - Cc (x.coeff 0)).orderTop := by
  rw [Risch.GC.le_orderTop_iff_coeff]
  intro i hi
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, coeff_single]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [if_neg h0, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show i < 0 by omega)) hx)

end Laurent
end Risch.AlgC.M1

namespace Risch.AlgC.M1
open Risch Risch.Hyp Polynomial Laurent HahnSeries
section Laurent
variable {C : Type} [Field C]

lemma nonneg_mul {x y : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (0 : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul]; simpa using add_le_add hx hy

end Laurent
end Risch.AlgC.M1

namespace Risch.AlgC.M1
open Risch Risch.Hyp Polynomial Laurent HahnSeries
section Laurent
variable {C : Type} [Field C]
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := C)

lemma coeff_zero_mul {x y : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop)
    (hy : (0 : WithTop ℤ) ≤ y.orderTop) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  set x' := x - Cc (x.coeff 0)
  set y' := y - Cc (y.coeff 0)
  have hx' := one_le_orderTop_sub_C hx
  have hy' := one_le_orderTop_sub_C hy
  have hxy : x * y = Cc (x.coeff 0 * y.coeff 0) + (Cc (x.coeff 0) * y' + (x' * y)) := by
    simp only [x', y', map_mul]; ring
  rw [hxy, HahnSeries.coeff_add, HahnSeries.C_apply, coeff_single, if_pos rfl, add_eq_left]
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le
    (show ((0 : ℤ) : WithTop ℤ) < ((1 : ℤ) : WithTop ℤ) from WithTop.coe_lt_coe.2 (by norm_num)) ?_)
  refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
  · rw [HahnSeries.orderTop_mul, show ((1 : ℤ) : WithTop ℤ) = 0 + ((1 : ℤ) : WithTop ℤ) by simp]
    exact add_le_add (orderTop_C _) hy'
  · rw [HahnSeries.orderTop_mul, show ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + 0 by simp]
    exact add_le_add hx' hy

end Laurent
end Risch.AlgC.M1
