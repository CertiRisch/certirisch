import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Rational.Derivation
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.GCInt.Witnessed
import Risch.Algebraic.Generic.Hyp.Laurent

universe u

/-!
# Generic declarations from `ResInf`

The declarations of `Risch.GCInt.ResInf` (ADR 0032 stage GI2: the residue at infinity (Decisions 6), the
Laurent-series part) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they
use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial
namespace Risch.GCInt
open Risch.Hyp Risch.Hyp.Laurent
section Generic
variable {K : Type*} [Field K]

lemma single_inv' (a : ℤ) {c : K} (hc : c ≠ 0) :
    (HahnSeries.single a c : LaurentSeries K)⁻¹ = HahnSeries.single (-a) c⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

lemma single_zpow (a : ℤ) {c : K} (hc : c ≠ 0) (S : ℤ) :
    (HahnSeries.single a c : LaurentSeries K) ^ S = HahnSeries.single (a * S) (c ^ S) := by
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow, zpow_natCast, nsmul_eq_mul, mul_comm]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, single_inv' _ (pow_ne_zero _ hc), zpow_neg,
      zpow_natCast, nsmul_eq_mul]
    congr 1; ring_nf

lemma single_eq_C_mul (j : ℤ) (a : K) :
    (HahnSeries.single j a : LaurentSeries K) = HahnSeries.C a * HahnSeries.single j 1 := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

lemma ld_single (a : ℤ) (c : K) :
    ld (HahnSeries.single a c : LaurentSeries K) = HahnSeries.single (a - 1) ((a : K) * c) := by
  ext n
  rw [ld, Laurent.coeff_derivative]
  by_cases hn : n = a - 1
  · subst hn; simp
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne (by omega), mul_zero]

lemma ofPowerSeries_inv {D : PowerSeries K} (hD : PowerSeries.constantCoeff D ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K D⁻¹ = (HahnSeries.ofPowerSeries ℤ K D)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← map_mul, PowerSeries.mul_inv_cancel D hD, map_one]

lemma res_single_mul' (j : ℤ) (F : PowerSeries K) :
    res (HahnSeries.single j (1 : K) * HahnSeries.ofPowerSeries ℤ K F) =
      if -1 - j < 0 then 0 else PowerSeries.coeff (-1 - j).natAbs F := by
  rw [Laurent.res, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]

/-- **The residue at a place over `∞`.** -/
lemma res_at_inf [CharZero K] (Z : LaurentSeries K) (e : ℕ) {c₁ : K} (hc : c₁ ≠ 0) (S : ℤ)
    {Num Den : PowerSeries K} (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (h : Z * (HahnSeries.single (e : ℤ) c₁) ^ S * HahnSeries.ofPowerSeries ℤ K Den =
      HahnSeries.ofPowerSeries ℤ K Num) :
    res (Z * ld (HahnSeries.single (e : ℤ) c₁)⁻¹) =
      -(e : K) * c₁⁻¹ * c₁ ^ (-S) *
        (if e + e * S < 0 then 0 else PowerSeries.coeff (e + e * S).natAbs (Num * Den⁻¹)) := by
  have hD0 : HahnSeries.ofPowerSeries ℤ K Den ≠ 0 := by
    intro h0; apply hDen
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      h0]; rfl
  have hτ : (HahnSeries.single (e : ℤ) c₁ : LaurentSeries K) ^ S ≠ 0 :=
    zpow_ne_zero _ (HahnSeries.single_ne_zero hc)
  have hZ : Z = HahnSeries.single (-(e * S)) (c₁ ^ (-S)) * HahnSeries.ofPowerSeries ℤ K (Num * Den⁻¹) := by
    rw [map_mul, ofPowerSeries_inv hDen, ← h, single_zpow _ hc, mul_assoc Z, mul_assoc Z,
      mul_inv_cancel_right₀ hD0, ← mul_assoc, mul_comm _ Z, mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hc)]
    exact (mul_one Z).symm
  rw [hZ, single_inv' _ hc, ld_single, mul_comm, ← mul_assoc, HahnSeries.single_mul_single,
    single_eq_C_mul, mul_assoc, res_smul, res_single_mul']
  have e1 : -1 - (-(e : ℤ) - 1 + -(e * S)) = e + e * S := by ring
  rw [e1]
  push_cast
  ring_nf

/-- Coefficient maps commute with `ld`. -/
lemma ld_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    ld (lmap ρ F) = lmap ρ (ld F) := by
  ext n
  rw [ld, Laurent.coeff_derivative, lmap_coeff, lmap_coeff, ld, Laurent.coeff_derivative, map_mul,
    map_intCast]

lemma res_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    res (lmap ρ F) = ρ (res F) := lmap_coeff ρ F (-1)

end Generic
end Risch.GCInt
