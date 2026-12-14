import Risch.GC.C2.Complete
import Risch.GC.C2.SeriesInv

/-!
# ADR 0065 C2, transport stage 1: what an expansion of `FF C` gives the C-witness

For a ring hom `ε : FF C →+* L((t))` with `ε(x) = xs`, `ε(y) = Y` (power series) and `ε` `K`-linear:
* `eps_poly`, `eps_biv`: polynomials in `x`, and in `x, y`, go to their values at `(xs, Y)`;
* **`evalSer_F_eq_zero`**: `F(xs, Y) = 0`; **`evalSer_Fy_ne_zero`**: `F_y(xs, Y) ≠ 0` (`ε` is injective);
* **`numT_eq`**: the true numerator series of the element with coordinates `u` is `ε(element)·D(xs)`
  (`vecL_mul_den`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Polynomial Risch.GC CompPoly

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} {L : Type} [Field L] [Algebra K L]

section Eps

variable (ε : FF C →+* LaurentSeries L) (xs Y : PowerSeries L)
  (hεx : ε (xF C) = ofPS L xs) (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K L a))
include hεx hεK

/-- Polynomials in `x`. -/
lemma eps_poly (p : K[X]) : ε (algebraMap K[X] (FF C) p) = ofPS L (Polynomial.aeval xs p) := by
  have h : ε.comp (algebraMap K[X] (FF C)) = (HahnSeries.ofPowerSeries ℤ L).comp (Polynomial.aeval xs).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      have h1 : (algebraMap K[X] (FF C)) (Polynomial.C a) = algebraMap K (FF C) a := by
        rw [IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]
      rw [h1, hεK, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      rw [← hεx, xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), RatFunc.algebraMap_X]
  exact congrArg (fun f => f p) h

variable (hεy : ε (yF C) = ofPS L Y)
include hεy

/-- Polynomials in `x, y`. -/
lemma eps_biv (Q : K[X][X]) :
    ε (Polynomial.eval₂ (algebraMap K[X] (FF C)) (yF C) Q) =
      ofPS L (Risch.AlgC.M4.evalSerL (Q.map (mapRingHom (algebraMap K L))) xs Y) := by
  rw [Risch.AlgC.M4.evalSerL, Polynomial.eval_map, Polynomial.eval₂_map, Polynomial.hom_eval₂, hεy,
    Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun p => ?_
  rw [RingHom.comp_apply, eps_poly ε xs hεx hεK, RingHom.comp_apply, RingHom.comp_apply, coe_eval₂RingHom,
    coe_mapRingHom, Polynomial.eval₂_map, Polynomial.aeval_def]
  congr 2
  exact RingHom.ext fun a => PowerSeries.algebraMap_apply

/-- **`F(xs, Y) = 0`.** -/
lemma evalSer_F_eq_zero : Risch.AlgC.M4.evalSerL (C.toPoly.map (mapRingHom (algebraMap K L))) xs Y = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [← eps_biv ε xs Y hεx hεK hεy, Risch.GC.K.eval₂_curve_yF, map_zero, map_zero]

/-- **`F_y(xs, Y) ≠ 0`** (`ε` is injective; `F` is separable). -/
lemma evalSer_Fy_ne_zero [Fact (Irreducible C.toPolyK)] :
    Risch.AlgC.M4.evalSerL ((derivative C.toPoly).map (mapRingHom (algebraMap K L))) xs Y ≠ 0 := by
  intro h
  have h1 := eps_biv ε xs Y hεx hεK hεy (derivative C.toPoly)
  rw [h, map_zero] at h1
  have h2 := ε.injective (h1.trans (map_zero ε).symm)
  have hirr : Irreducible C.toPolyK := Fact.out
  have hsep : C.toPolyK.Separable := hirr.separable
  apply hsep.aeval_derivative_ne_zero (x := yF C) (by rw [yF, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  show Polynomial.aeval (yF C) (derivative (C.toPoly.map (algebraMap K[X] (RatFunc K)))) = 0
  rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact h2

end Eps

section Num

variable {B : OrderBasis K} {mc : MaxCert K} [Fact (Irreducible C.toPolyK)]
variable {W : Type} [Inhabited W] (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))]
  (ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)) (Y : PowerSeries (Risch.GC.K.Kμ w.μ))
  (hεx : ε (xF C) = ofPS _ (Risch.GC.K.xPS w))
  (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K _ a))
  (hεy : ε (yF C) = ofPS _ Y)
include hεx hεK hεy

/-- **The true numerator series is `ε(element)·D(xs)`.** -/
lemma numT_eq (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly K)) (Zu : PowerSeries (Risch.GC.K.Kμ w.μ))
    (hZ : ε (Risch.GC.K.vecL B C u) = ofPS _ Zu) : numT C B w Y u = Zu * denT C B w := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hD := eps_poly ε (Risch.GC.K.xPS w) hεx hεK (tp (denExcept B C.n C.n))
  rw [map_mul, ← hZ, denT, ← hD, ← map_mul, Risch.GC.K.vecL_mul_den hmax,
    Risch.GC.K.yval_eq_sum (C := C) _ C.n (Risch.GC.K.length_numPolyL hmax u), map_sum, numT, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, eps_poly ε (Risch.GC.K.xPS w) hεx hεK, hεy]

end Num

end Risch.GC.C2
