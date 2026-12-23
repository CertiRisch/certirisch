import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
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
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.LinearCombination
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
import Risch.GC.K.OrderGlue
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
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

/-!
# Generic declarations from `H3`

The declarations of `Risch.AlgC.M4.P3.H3` (ADR 0062 P3, H3: system (11) is uniquely solvable modulo `V` (Trager pp.
46–48)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They
live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.AlgC.M4.P3
open Polynomial Risch.GC Risch.GC.K IsDedekindDomain
section Series
variable {L : Type*} [Field L] [CharZero L]
local notation "dS" => PowerSeries.derivative (R := L)

lemma X_mul_derivative_X_pow_mul (n : ℕ) (a : PowerSeries L) :
    PowerSeries.X * dS (PowerSeries.X ^ n * a) =
      (n : PowerSeries L) * PowerSeries.X ^ n * a + PowerSeries.X ^ (n + 1) * dS a := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X]
  rcases n with _ | n
  · simp
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **H3a.** If `ord f = e`, `ord g = m` and `m ≠ k·e` in `L`, then `ord (X·(f·g′ − k·f′·g)) = e + m`. -/
theorem order_wronskian (f g : PowerSeries L) (e m k : ℕ) (hf : f.order = e) (hg : g.order = m)
    (hmk : (m : L) ≠ k * e) :
    (PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g)).order = ((e + m : ℕ) : ℕ∞) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  set a := f.divXPowOrder
  set b := g.divXPowOrder
  have hfa : f = PowerSeries.X ^ e * a := by
    have := (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    rw [hf] at this; simpa using this.symm
  have hgb : g = PowerSeries.X ^ m * b := by
    have := (PowerSeries.X_pow_order_mul_divXPowOrder (f := g))
    rw [hg] at this; simpa using this.symm
  have ha0 : PowerSeries.constantCoeff a ≠ 0 := fun h => hf0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  have hb0 : PowerSeries.constantCoeff b ≠ 0 := fun h => hg0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  have key : PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g) =
      PowerSeries.X ^ (e + m) * (((m : PowerSeries L) - (k : PowerSeries L) * (e : PowerSeries L)) * a * b +
        PowerSeries.X * (a * dS b - (k : PowerSeries L) * dS a * b)) := by
    have h1 := X_mul_derivative_X_pow_mul m b
    have h2 := X_mul_derivative_X_pow_mul e a
    calc PowerSeries.X * (f * dS g - (k : PowerSeries L) * dS f * g)
        = f * (PowerSeries.X * dS g) - (k : PowerSeries L) * (PowerSeries.X * dS f) * g := by ring
      _ = PowerSeries.X ^ e * a * ((m : PowerSeries L) * PowerSeries.X ^ m * b + PowerSeries.X ^ (m + 1) * dS b) -
          (k : PowerSeries L) * ((e : PowerSeries L) * PowerSeries.X ^ e * a + PowerSeries.X ^ (e + 1) * dS a) *
            (PowerSeries.X ^ m * b) := by
          rw [hfa, hgb, h1, h2]
      _ = _ := by ring
  have hQ : PowerSeries.constantCoeff (((m : PowerSeries L) - (k : PowerSeries L) * (e : PowerSeries L)) * a * b +
      PowerSeries.X * (a * dS b - (k : PowerSeries L) * dS a * b)) ≠ 0 := by
    simp only [map_add, map_mul, map_sub, map_natCast, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hmk) ha0) hb0
  rw [key, PowerSeries.order_mul, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hQ)),
    add_zero]

end Series
end Risch.AlgC.M4.P3
