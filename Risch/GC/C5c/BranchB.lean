import Risch.GC.C5c.BranchA

/-!
# ADR 0065 C5c-5, S11 (part 2): the expansion at `A`

`epsA : FF C →+* ℚ((s))`, `x ↦ x_A + s`, `y ↦ Y` for a root `Y ∈ ℚ⟦s⟧` of `F(x_A + s, Y) = 0` (`AdjoinRoot.lift`, as
ADR 0025's `exists_expansion`, here with `x(t) = x_A + s`). On `ℚ[x]` it is `p ↦ p(x_A + s)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ ℚ

/-- `p ↦ p(x_A + s)`. -/
noncomputable def atAHom (xA : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  eval₂RingHom PowerSeries.C (PowerSeries.C xA + PowerSeries.X)

lemma atAHom_apply (xA : ℚ) (p : ℚ[X]) : atAHom xA p = atA xA p := rfl

lemma atA_ne_zero (xA : ℚ) {p : ℚ[X]} (hp : p ≠ 0) : atA xA p ≠ 0 := by
  rw [show atA xA p = shiftPS xA p from rfl, shiftPS_eq_taylor]
  intro h
  rw [Polynomial.coe_eq_zero_iff] at h
  exact hp (Polynomial.taylor_injective xA (h.trans (map_zero _).symm))

/-- `ℚ(x) → ℚ((s))`, `x ↦ x_A + s`. -/
noncomputable def epsAQ (xA : ℚ) : RatFunc ℚ →+* LaurentSeries ℚ :=
  RatFunc.liftRingHom ((HahnSeries.ofPowerSeries ℤ ℚ).comp (atAHom xA)) fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply] at hp ⊢
    exact fun h0 => atA_ne_zero xA hp (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))

lemma epsAQ_algebraMap (xA : ℚ) (p : ℚ[X]) :
    epsAQ xA (algebraMap ℚ[X] (RatFunc ℚ) p) = ofPS (atA xA p) := by
  rw [epsAQ, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) p), ← map_one (algebraMap ℚ[X] _),
    RatFunc.liftRingHom_apply_div]
  simp only [RingHom.comp_apply, atAHom_apply]
  rw [show atA xA 1 = 1 from Polynomial.eval₂_one _ _, map_one, div_one]

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)]

lemma eval₂_toPolyK_A (xA : ℚ) (Y : PowerSeries ℚ)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) :
    C.toPolyK.eval₂ (epsAQ xA) (ofPS Y) = 0 := by
  have hcomp : (epsAQ xA).comp (algebraMap ℚ[X] (RatFunc ℚ)) = (HahnSeries.ofPowerSeries ℤ ℚ).comp (atAHom xA) :=
    RingHom.ext (epsAQ_algebraMap xA)
  rw [Curve.toPolyK, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
  rw [show C.toPoly.eval₂ (atAHom xA) Y = Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y from
    (Polynomial.eval_map _ _).symm, hY, map_zero]

/-- **The expansion at `A`.** -/
noncomputable def epsA (xA : ℚ) (Y : PowerSeries ℚ)
    (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0) : FF C →+* LaurentSeries ℚ :=
  AdjoinRoot.lift (epsAQ xA) (ofPS Y) (eval₂_toPolyK_A xA Y hY)

variable (xA : ℚ) (Y : PowerSeries ℚ) (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0)

lemma epsA_poly (p : ℚ[X]) : epsA xA Y hY (algebraMap ℚ[X] (FF C) p) = ofPS (atA xA p) := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), epsA, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    epsAQ_algebraMap]

lemma epsA_ratFunc (r : RatFunc ℚ) : epsA xA Y hY (algebraMap (RatFunc ℚ) (FF C) r) = epsAQ xA r := by
  rw [epsA, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

lemma epsA_y : epsA xA Y hY (yF C) = ofPS Y := by
  rw [yF, epsA, AdjoinRoot.lift_root]

lemma epsA_x : epsA xA Y hY (xF C) = ofPS (PowerSeries.C xA + PowerSeries.X) := by
  rw [xF, epsA_ratFunc, ← RatFunc.algebraMap_X, epsAQ_algebraMap]
  simp [atA]

lemma epsA_rat (q : ℚ) : epsA xA Y hY (algebraMap ℚ (FF C) q) = HahnSeries.C q := by
  rw [show algebraMap ℚ (FF C) q = algebraMap ℚ[X] (FF C) (Polynomial.C q) by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply], epsA_poly]
  simp [atA, HahnSeries.ofPowerSeries_C]

/-- A power series with nonzero constant term is invertible in `ℚ((s))`, with inverse its series inverse. -/
lemma ofPS_inv {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f ≠ 0) : (ofPS f)⁻¹ = ofPS f⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel _ hf, map_one]

end Risch.GC.C5c
