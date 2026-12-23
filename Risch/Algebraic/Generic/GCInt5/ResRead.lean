import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Div.G4a
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness
import Risch.Algebraic.Generic.GCInt.GIS4
import Risch.Algebraic.Generic.GCInt.ResInf
import Risch.Algebraic.Generic.Hyp.Laurent

universe u

/-!
# Generic declarations from `ResRead`

The declarations of `Risch.GCInt5.ResRead` (ADR 0035 (GI5a): residues read off G2's place witnesses (GI5-S1a,
GI5-S1b)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They
live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
open Polynomial CompPoly
open scoped Differential
namespace Risch.GCInt
open Risch.GC Risch.Hyp
section Generic
open Risch.Hyp.Laurent
variable {K : Type*} [Field K]

/-- **The residue at a finite place** (`x = α + c₁ tᵉ`): with `Z · tᵒ · Den = Num` (`Den` a unit),
`res(Z · ld x) = e·c₁·[t^{o−e}](Num/Den)`. -/
lemma res_at_fin [CharZero K] (Z : LaurentSeries K) (α c₁ : K) (e o : ℕ)
    {Num Den : PowerSeries K} (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (h : Z * HahnSeries.single (o : ℤ) 1 * HahnSeries.ofPowerSeries ℤ K Den =
      HahnSeries.ofPowerSeries ℤ K Num) :
    res (Z * ld (algebraMap K (LaurentSeries K) α + HahnSeries.single (e : ℤ) c₁)) =
      (e : K) * c₁ * (if (o : ℤ) - e < 0 then 0 else
        PowerSeries.coeff ((o : ℤ) - e).toNat (Num * Den⁻¹)) := by
  have hD0 : HahnSeries.ofPowerSeries ℤ K Den ≠ 0 := by
    intro h0; apply hDen
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      h0]; rfl
  have hZ : Z = HahnSeries.single (-(o : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K (Num * Den⁻¹) := by
    rw [map_mul, ofPowerSeries_inv hDen, ← h, mul_assoc Z, mul_assoc Z, mul_inv_cancel_right₀ hD0,
      ← mul_assoc, mul_comm _ Z, mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    exact (mul_one Z).symm
  have hld : ld (algebraMap K (LaurentSeries K) α + HahnSeries.single (e : ℤ) c₁) =
      HahnSeries.single ((e : ℤ) - 1) ((e : K) * c₁) := by
    rw [show algebraMap K (LaurentSeries K) α = HahnSeries.single 0 α by
        rw [← C_eq_algebraMap', HahnSeries.C_apply], ld, map_add, ← ld,
      ← ld, ld_single, ld_single]
    simp
  rw [hld, hZ, mul_comm, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    single_eq_C_mul, mul_assoc, res_smul, res_single_mul']
  have e1 : -1 - ((e : ℤ) - 1 + -(o : ℤ)) = (o : ℤ) - e := by ring
  rw [e1]
  split_ifs with h1
  · rfl
  · rw [show ((o : ℤ) - e).natAbs = ((o : ℤ) - e).toNat by omega]

end Generic
end Risch.GCInt
