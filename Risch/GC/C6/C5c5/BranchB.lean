import Risch.GC.C6.C5c5.BranchA
import Risch.GC.C5c.RedL4a

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), S11 (part 2): the expansion at `A`

`epsA : FF C →+* K((s))`, `x ↦ x_A + s`, `y ↦ Y` for a root `Y ∈ K⟦s⟧` of `F(x_A + s, Y) = 0` (`AdjoinRoot.lift`, as
ADR 0025's `exists_expansion`, here with `x(t) = x_A + s`). On `K[x]` it is `p ↦ p(x_A + s)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (TabAlg holoIdxC)

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

/-- `p ↦ p(x_A + s)`. -/
noncomputable def atAHom (xA : K) : K[X] →+* PowerSeries K :=
  eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)

lemma atAHom_apply (xA : K) (p : K[X]) : atAHom xA p = atAK xA p := rfl

lemma atA_ne_zero (xA : K) {p : K[X]} (hp : p ≠ 0) : atAK xA p ≠ 0 := by
  rw [show atAK xA p = shiftPS xA p from rfl, shiftPS_eq_taylor]
  intro h
  rw [Polynomial.coe_eq_zero_iff] at h
  exact hp (Polynomial.taylor_injective xA (h.trans (map_zero _).symm))

/-- `K(x) → K((s))`, `x ↦ x_A + s`. -/
noncomputable def epsAQ (xA : K) : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom ((HahnSeries.ofPowerSeries ℤ K).comp (atAHom xA)) fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply] at hp ⊢
    exact fun h0 => atA_ne_zero xA hp (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))

lemma epsAQ_algebraMap (xA : K) (p : K[X]) :
    epsAQ xA (algebraMap K[X] (RatFunc K) p) = ofPS (atAK xA p) := by
  rw [epsAQ, ← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] _),
    RatFunc.liftRingHom_apply_div]
  simp only [RingHom.comp_apply, atAHom_apply]
  rw [show atAK xA 1 = 1 from Polynomial.eval₂_one _ _, map_one, div_one]

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

lemma eval₂_toPolyK_A (xA : K) (Y : PowerSeries K)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) :
    C.toPolyK.eval₂ (epsAQ xA) (ofPS Y) = 0 := by
  have hcomp : (epsAQ xA).comp (algebraMap K[X] (RatFunc K)) = (HahnSeries.ofPowerSeries ℤ K).comp (atAHom xA) :=
    RingHom.ext (epsAQ_algebraMap xA)
  rw [Curve.toPolyK, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
  rw [show C.toPoly.eval₂ (atAHom xA) Y = Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y from
    (Polynomial.eval_map _ _).symm, hY, map_zero]

/-- **The expansion at `A`.** -/
noncomputable def epsA (xA : K) (Y : PowerSeries K)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) : FF C →+* LaurentSeries K :=
  AdjoinRoot.lift (epsAQ xA) (ofPS Y) (eval₂_toPolyK_A xA Y hY)

variable (xA : K) (Y : PowerSeries K) (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0)

lemma epsA_poly (p : K[X]) : epsA xA Y hY (algebraMap K[X] (FF C) p) = ofPS (atAK xA p) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), epsA, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    epsAQ_algebraMap]

lemma epsA_ratFunc (r : RatFunc K) : epsA xA Y hY (algebraMap (RatFunc K) (FF C) r) = epsAQ xA r := by
  rw [epsA, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

lemma epsA_y : epsA xA Y hY (yF C) = ofPS Y := by
  rw [yF, epsA, AdjoinRoot.lift_root]

lemma epsA_x : epsA xA Y hY (xF C) = ofPS (PowerSeries.C xA + PowerSeries.X) := by
  rw [xF, epsA_ratFunc, ← RatFunc.algebraMap_X, epsAQ_algebraMap]
  simp [atAK]

lemma epsA_rat (q : K) : epsA xA Y hY (algebraMap K (FF C) q) = HahnSeries.C q := by
  rw [show algebraMap K (FF C) q = algebraMap K[X] (FF C) (Polynomial.C q) by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply], epsA_poly]
  simp [atAK, HahnSeries.ofPowerSeries_C]

/-- A power series with nonzero constant term is invertible in `K((s))`, with inverse its series inverse. -/
lemma ofPS_inv {f : PowerSeries K} (hf : PowerSeries.constantCoeff f ≠ 0) : (ofPS f)⁻¹ = ofPS f⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel _ hf, map_one]

end Risch.GC.C5c.OverK
