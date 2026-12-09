import Risch.AlgC.M4.Step56f

/-!
# ADR 0062 PK′, step 6 (part g): Laurent-series toolkit for the residue

`ofPS P · s^{-m}` has residue `[s^{m−1}] P`; units invert inside `ofPS`; the sheets' values on `x`, constants and `F_y`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

section Laurent

variable {L : Type} [Field L]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ L

theorem inv_ofPS_X_pow (m : ℕ) : (ofPS (PowerSeries.X ^ m))⁻¹ = HahnSeries.single (-(m : ℤ)) (1 : L) := by
  rw [HahnSeries.ofPowerSeries_X_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl

theorem coeff_ofPS_mul_inv (P : PowerSeries L) (m : ℕ) (hm : 1 ≤ m) :
    (ofPS P * (ofPS (PowerSeries.X ^ m))⁻¹).coeff (-1) = PowerSeries.coeff (m - 1) P := by
  rw [inv_ofPS_X_pow, mul_comm, show (-1 : ℤ) = ((m - 1 : ℕ) : ℤ) + -(m : ℤ) by omega,
    HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]

theorem inv_ofPS (G : PowerSeries L) (hG : PowerSeries.constantCoeff G ≠ 0) : (ofPS G)⁻¹ = ofPS G⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.mul_inv_cancel _ hG, map_one]

theorem coeff_X_pow_mul_eq_zero (P : PowerSeries L) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff (m - 1) (PowerSeries.X ^ m * P) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']; simp only [show ¬ m ≤ m - 1 by omega, ↓reduceIte]

end Laurent

section SheetValues

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {L : Type} [Field L] (φ : K →+* L) (ξ : L) (Y : PowerSeries L)
  (hY : evalSerL (C.toPoly.map (mapRingHom φ)) (PowerSeries.C ξ + PowerSeries.X) Y = 0)

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ L

omit [DecidableEq K] [CharZero K] in
theorem sheetL_poly (q : K[X]) :
    sheetL ξ C φ Y hY (algebraMap K[X] (FF C) q) = ofPS (shPoly φ ξ q) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), sheetL_algebraMap, iota0_algebraMap]

omit [DecidableEq K] [CharZero K] in
theorem sheetL_const (c : K) : sheetL ξ C φ Y hY (algebraMap K (FF C) c) = ofPS (PowerSeries.C (φ c)) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (FF C), sheetL_poly]; simp [shPoly]

omit [DecidableEq K] [CharZero K] in
theorem sheetL_xF : sheetL ξ C φ Y hY (xF C) = ofPS (PowerSeries.C ξ + PowerSeries.X) := by
  rw [xF_eq, sheetL_poly]; simp [shPoly]

theorem FyF_eq : FyF C = toFFK C (AdjoinRoot.mk C.toPoly (derivative C.toPoly)) := by
  show Polynomial.aeval (yF C) (derivative (C.toPoly.map (algebraMap K[X] (RatFunc K)))) = _
  rw [derivative_map, aeval_map_algebraMap, toFFK, AdjoinRoot.lift_mk, aeval_def]

theorem inRK_eq_toFFK (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b) :
    z = toFFK C (AdjoinRoot.mk C.toPoly (bivOfVec b)) := by
  rw [hz, toFFK, AdjoinRoot.lift_mk, bivOfVec, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_monomial, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]

end SheetValues

end Risch.AlgC.M4
