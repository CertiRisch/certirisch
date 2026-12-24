import Risch.GK.GCInt.Herm
import Risch.Algebraic.Generic.GC.C3.Chain

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3: the chain rule along an expansion (Trager, p. 47)

Ported from `Risch/GC/C3/Chain.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

For an expansion `ε : FF C → L((t))` with `ε(x) = Xs`, `ε(y) = Ys` (power series) and `ε` `K`-linear:
* `deriv_evalSerL`: `d/dt Q(Xs, Ys) = Q_x(Xs, Ys)·Xs′ + Q_y(Xs, Ys)·Ys′` (power series);
* `deriv_biv`: `(Q(x, y))′ = Q_x(x, y) + Q_y(x, y)·y′` in `FF C` (GI-D6's derivation);
* **`eps_deriv`**: `ε(Q(x, y)′)·Xs′ = d/dt ε(Q(x, y))`, the derivation extended to the completion (Trager p. 47).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding dXL_map deriv_biv eps_deriv eps_yprime eval₂_eq_aeval_map mapCoeffs_map_alg


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly Risch.AlgC.M4
open Risch.GC
open scoped Differential Risch

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Series

variable {L : Type} [Field L]

local notation "dS" => PowerSeries.derivative (R := L)

end Series

section FF

/-- GI-D6's local instance (ADR 0032): `FF C` carries the extension of `d/dx`. -/
local instance instFactMonicC3 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "alg" => algebraMap (Polynomial K) (RatFunc K)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma eval₂_eq_aeval_map (Q : K[X][X]) :
    Polynomial.eval₂ ιA (yF C) Q = Polynomial.aeval (yF C) (Q.map alg) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]

lemma mapCoeffs_map_alg (Q : K[X][X]) :
    Differential.mapCoeffs (Q.map alg) = (dXL Q).map alg := by
  ext1 i
  rw [Differential.coeff_mapCoeffs, Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL', Risch.GK.GCInt.deriv_alg]

/-- `(Q(x, y))′ = Q_x(x, y) + Q_y(x, y)·y′`. -/
lemma deriv_biv (Q : K[X][X]) :
    (Polynomial.eval₂ ιA (yF C) Q)′ =
      Polynomial.eval₂ ιA (yF C) (dXL Q) + Polynomial.eval₂ ιA (yF C) (derivative Q) * (yF C)′ := by
  rw [eval₂_eq_aeval_map, eval₂_eq_aeval_map, eval₂_eq_aeval_map, Differential.deriv_aeval_eq,
    mapCoeffs_map_alg, Polynomial.derivative_map]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma dXL_map {L : Type} [Field L] (f : K →+* L) (Q : K[X][X]) :
    dXL (Q.map (mapRingHom f)) = (dXL Q).map (mapRingHom f) := by
  ext1 i
  rw [coeff_dXL', Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL']
  exact Polynomial.derivative_map _ _

section Eps

variable {L : Type} [Field L] [Algebra K L]
variable (ε : FF C →+* LaurentSeries L) (Xs Ys : PowerSeries L)
  (hεx : ε (xF C) = ofPS L Xs) (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K L a))
  (hεy : ε (yF C) = ofPS L Ys)
include hεx hεK hεy

local notation "dS" => PowerSeries.derivative (R := L)
local notation "mL" => mapRingHom (algebraMap K L)

/-- `ε(y′)·Xs′ = Ys′`. -/
lemma eps_yprime : ε ((yF C)′) * ofPS L (dS Xs) = ofPS L (dS Ys) := by
  set F := C.toPoly
  have hF0 : Polynomial.eval₂ ιA (yF C) F = 0 := Risch.GC.K.eval₂_curve_yF C
  have hd := deriv_biv (C := C) F
  rw [hF0, Derivation.map_zero] at hd
  have he := congrArg ε hd
  rw [map_zero, map_add, map_mul, Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy,
    Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy] at he
  have hch := deriv_evalSerL Xs Ys (F.map mL)
  rw [Risch.GC.C2.evalSer_F_eq_zero ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy, Derivation.map_zero, dXL_map,
    Polynomial.derivative_map] at hch
  have hB := Risch.GC.C2.evalSer_Fy_ne_zero ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy
  set A := evalSerL ((dXL F).map mL) Xs Ys
  set Bf := evalSerL ((derivative F).map mL) Xs Ys
  have hB' : ofPS L Bf ≠ 0 := fun h => hB (HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]))
  apply mul_left_cancel₀ hB'
  have h1 : ofPS L A * ofPS L (dS Xs) + ofPS L Bf * ofPS L (dS Ys) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, ← hch, map_zero]
  linear_combination (-(ofPS L (dS Xs))) * he - h1

/-- **The chain rule along `ε`** (Trager p. 47): `ε(Q(x, y)′)·Xs′ = d/dt Q(Xs, Ys)`. -/
theorem eps_deriv (Q : K[X][X]) :
    ε ((Polynomial.eval₂ ιA (yF C) Q)′) * ofPS L (dS Xs) = ofPS L (dS (evalSerL (Q.map mL) Xs Ys)) := by
  rw [deriv_biv, map_add, map_mul, Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy,
    Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy, deriv_evalSerL, dXL_map, Polynomial.derivative_map,
    map_add, map_mul, map_mul, ← eps_yprime ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy]
  ring

end Eps

end FF

end Risch.GK.C3
