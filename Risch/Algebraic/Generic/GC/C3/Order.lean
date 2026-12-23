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

/-!
# Generic declarations from `Order`

The declarations of `Risch.GC.C3.Order` (ADR 0065 C3: Trager's Lemma [2] along an expansion (pp. 46–47)) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GC.C3
open Polynomial Risch.GC CompPoly
open scoped Differential Risch
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ
section Ord
variable {L : Type} [Field L]

lemma ord_ofPS_nonneg (F : PowerSeries L) : 0 ≤ (ofPS L F).order := by
  by_cases hf : ofPS L F = 0
  · rw [hf, HahnSeries.order_zero]
  by_contra hlt
  refine HahnSeries.coeff_order_eq_zero.not.mpr hf ?_
  rw [PowerSeries.coeff_coe, if_pos (not_le.mp hlt)]

lemma ord_ofPS_unit {F : PowerSeries L} (hF : PowerSeries.constantCoeff F ≠ 0) : (ofPS L F).order = 0 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (ord_ofPS_nonneg F)
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hF

/-- The Laurent order of a nonzero power series is its order. -/
lemma ord_ofPS {F : PowerSeries L} (hF : F ≠ 0) : (ofPS L F).order = (F.order.toNat : ℤ) := by
  have hFu : F = PowerSeries.X ^ F.order.toNat * F.divXPowOrder := PowerSeries.X_pow_order_mul_divXPowOrder.symm
  have hu : PowerSeries.constantCoeff F.divXPowOrder ≠ 0 := by
    rw [Ne, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]; exact hF
  have hu0 : ofPS L F.divXPowOrder ≠ 0 := fun h => hu (by
    rw [show F.divXPowOrder = 0 from HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]), map_zero])
  conv_lhs => rw [hFu]
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.order_mul (by simp) hu0,
    ord_ofPS_unit hu, add_zero, HahnSeries.order_single (one_ne_zero)]

end Ord
end Risch.GC.C3

set_option linter.unusedSectionVars false
namespace Risch.GC.C3
open Polynomial Risch.GC CompPoly
open scoped Differential Risch
section Ord
variable {L : Type} [Field L]

/-- `X^(ord N − 1)` divides `N′`. -/
lemma X_pow_dvd_derivative (N : PowerSeries L) :
    PowerSeries.X ^ (N.order.toNat - 1) ∣ PowerSeries.derivative (R := L) N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_derivative]
  by_cases hN : N = 0
  · simp [hN]
  have : ((m + 1 : ℕ) : ℕ∞) < N.order := by
    rw [← ENat.coe_toNat (show N.order ≠ ⊤ by rwa [Ne, PowerSeries.order_eq_top])]; exact_mod_cast (by omega)
  rw [PowerSeries.coeff_of_lt_order _ this, zero_mul]

lemma X_pow_order_dvd (N : PowerSeries L) : PowerSeries.X ^ N.order.toNat ∣ N :=
  ⟨N.divXPowOrder, PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩

lemma ord_ne_top {N : PowerSeries L} (hN : N ≠ 0) : N.order = (N.order.toNat : ℕ∞) :=
  (ENat.coe_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm

end Ord
end Risch.GC.C3

set_option linter.unusedSectionVars false
namespace Risch.GC.C3
open Polynomial Risch.GC CompPoly
open scoped Differential Risch
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ
section Ord
variable {L : Type} [Field L]

/-- The Laurent orders in the cleared identity. -/
lemma ord_cleared {N D : PowerSeries L} (hN : N ≠ 0) (hD : D ≠ 0) {w : LaurentSeries L} (hw : w ≠ 0)
    (h : ofPS L D * w = ofPS L N) : w.order = (N.order.toNat : ℤ) - D.order.toNat := by
  have hD0 : ofPS L D ≠ 0 := fun h0 => hD (HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero]))
  have := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul hD0 hw, ord_ofPS hD, ord_ofPS hN] at this
  omega

end Ord
end Risch.GC.C3
