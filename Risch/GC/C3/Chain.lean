import Risch.GC.C2.Expand
import Risch.GCInt.Herm
import Risch.AlgC.M4.Normality

/-!
# ADR 0065 C3: the chain rule along an expansion (Trager, p. 47)

For an expansion `ε : FF C → L((t))` with `ε(x) = Xs`, `ε(y) = Ys` (power series) and `ε` `ℚ`-linear:
* `deriv_evalSerL`: `d/dt Q(Xs, Ys) = Q_x(Xs, Ys)·Xs′ + Q_y(Xs, Ys)·Ys′` (power series);
* `deriv_biv`: `(Q(x, y))′ = Q_x(x, y) + Q_y(x, y)·y′` in `FF C` (GI-D6's derivation);
* **`eps_deriv`**: `ε(Q(x, y)′)·Xs′ = d/dt ε(Q(x, y))`, the derivation extended to the completion (Trager p. 47).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly Risch.AlgC.M4
open scoped Differential Risch

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Series

variable {L : Type} [Field L]

local notation "dS" => PowerSeries.derivative (R := L)

lemma evalSerL_C (Xs Ys : PowerSeries L) (q : L[X]) :
    evalSerL (Polynomial.C q) Xs Ys = Polynomial.aeval Xs q := by
  simp [evalSerL, Polynomial.aeval_def, PowerSeries.algebraMap_eq]

lemma evalSerL_X (Xs Ys : PowerSeries L) : evalSerL (Polynomial.X : L[X][X]) Xs Ys = Ys := by
  simp [evalSerL]

/-- **The chain rule** for power series. -/
theorem deriv_evalSerL (Xs Ys : PowerSeries L) (a : L[X][X]) :
    dS (evalSerL a Xs Ys) = evalSerL (dXL a) Xs Ys * dS Xs + evalSerL (derivative a) Xs Ys * dS Ys := by
  have hmul : ∀ a b : L[X][X], evalSerL (a * b) Xs Ys = evalSerL a Xs Ys * evalSerL b Xs Ys := by
    intro a b; simp [evalSerL]
  have hadd : ∀ a b : L[X][X], evalSerL (a + b) Xs Ys = evalSerL a Xs Ys + evalSerL b Xs Ys := by
    intro a b; simp [evalSerL]
  induction a using Polynomial.induction_on with
  | C q =>
    rw [evalSerL_C, Derivation.map_aeval, dXL_C, evalSerL_C, derivative_C]
    simp [evalSerL, smul_eq_mul]
  | add a b ha hb =>
    rw [hadd, Derivation.map_add, ha, hb, dXL_add', hadd, derivative_add, hadd]; ring
  | monomial k q ih =>
    have hX : dXL (X : L[X][X]) = 0 := by simp [dXL, support_X]
    have e1 : dXL (Polynomial.C q * X ^ k * X) = dXL (Polynomial.C q * X ^ k) * X := by
      rw [dXL_mul, hX, mul_zero, add_zero]
    have e2 : derivative (Polynomial.C q * X ^ k * X) = derivative (Polynomial.C q * X ^ k) * X +
        Polynomial.C q * X ^ k := by
      rw [derivative_mul (f := Polynomial.C q * X ^ k) (g := X), derivative_X, mul_one]
    rw [pow_succ, ← mul_assoc, hmul, Derivation.leibniz, ih, e1, e2]
    simp only [hmul, hadd, evalSerL_X, smul_eq_mul]
    ring

end Series

section FF

/-- GI-D6's local instance (ADR 0032): `FF C` carries the extension of `d/dx`. -/
local instance instFactMonicC3 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "alg" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

lemma eval₂_eq_aeval_map (Q : ℚ[X][X]) :
    Polynomial.eval₂ ιA (yF C) Q = Polynomial.aeval (yF C) (Q.map alg) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]

lemma mapCoeffs_map_alg (Q : ℚ[X][X]) :
    Differential.mapCoeffs (Q.map alg) = (dXL Q).map alg := by
  ext1 i
  rw [Differential.coeff_mapCoeffs, Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL', Risch.GCInt.deriv_alg]

/-- `(Q(x, y))′ = Q_x(x, y) + Q_y(x, y)·y′`. -/
lemma deriv_biv (Q : ℚ[X][X]) :
    (Polynomial.eval₂ ιA (yF C) Q)′ =
      Polynomial.eval₂ ιA (yF C) (dXL Q) + Polynomial.eval₂ ιA (yF C) (derivative Q) * (yF C)′ := by
  rw [eval₂_eq_aeval_map, eval₂_eq_aeval_map, eval₂_eq_aeval_map, Differential.deriv_aeval_eq,
    mapCoeffs_map_alg, Polynomial.derivative_map]

lemma dXL_map {L : Type} [Field L] (f : ℚ →+* L) (Q : ℚ[X][X]) :
    dXL (Q.map (mapRingHom f)) = (dXL Q).map (mapRingHom f) := by
  ext1 i
  rw [coeff_dXL', Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL']
  exact Polynomial.derivative_map _ _

section Eps

variable {L : Type} [Field L] [Algebra ℚ L]
variable (ε : FF C →+* LaurentSeries L) (Xs Ys : PowerSeries L)
  (hεx : ε (xF C) = ofPS L Xs) (hεK : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ L a))
  (hεy : ε (yF C) = ofPS L Ys)
include hεx hεK hεy

local notation "dS" => PowerSeries.derivative (R := L)
local notation "mL" => mapRingHom (algebraMap ℚ L)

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
theorem eps_deriv (Q : ℚ[X][X]) :
    ε ((Polynomial.eval₂ ιA (yF C) Q)′) * ofPS L (dS Xs) = ofPS L (dS (evalSerL (Q.map mL) Xs Ys)) := by
  rw [deriv_biv, map_add, map_mul, Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy,
    Risch.GC.C2.eps_biv ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy, deriv_evalSerL, dXL_map, Polynomial.derivative_map,
    map_add, map_mul, map_mul, ← eps_yprime ε Xs Ys hεx (fun a => by simpa only [eq_ratCast] using hεK a) hεy]
  ring

end Eps

end FF

end Risch.GC.C3
