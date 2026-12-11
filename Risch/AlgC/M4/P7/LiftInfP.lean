import Risch.AlgC.M4.P7.LiftP
import Risch.AlgC.M4.P6.InfLink
import Risch.AlgC.M4.P6.AtInf
import Risch.AlgC.M4.Chart

/-!
# ADR 0062 P7 (A2, step 2): orders at the points at infinity are valuations

On P (`infExp = 1`), `t = 1/x` and `w = y/x` on `C.atInf`. For `z = Σ bₖ yᵏ` with weights `deg bₖ + k ≤ M`,
`t^M·φ(z) = Σ reflect_{M−k}(bₖ)(t)·wᵏ` (`inRK_phiInf`, Mathlib's `eval₂_reflect_mul_pow`). So the order of `z` at
a point `.inr u` over a place at infinity `w` (`ordInfDatum`, read along the branch of `F*` at `(0, u)`) is the
valuation, through the finite bridge on `C.atInf` at `(0, u)` (`ordAff_val_fin`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

theorem algebraMap_eq_eval₂ {D : Curve K} [Fact (Irreducible D.toPolyK)] (q : K[X]) :
    algebraMap (Polynomial K) (FF D) q = q.eval₂ (algebraMap K (FF D)) (xF D) := by
  rw [Risch.GC.K.xF_eq_algebraMap]
  have h : (algebraMap (Polynomial K) (FF D)) = eval₂RingHom (algebraMap K (FF D)) (algebraMap (Polynomial K) (FF D) X) :=
    Polynomial.ringHom_ext (fun c => by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; simp) (by simp)
  exact RingHom.congr_fun h q

/-- **`t^M·φ(z)` in reflected coordinates.** -/
theorem phiInf_mul_pow (hE : C.infExp = 1) (z : FF C) (b : Fin C.n → K[X]) (hz : InRK C z b) (M : ℕ)
    (hM : ∀ k : Fin C.n, (b k).natDegree + k ≤ M) :
    phiInf C z * xF C.atInf ^ M =
      ∑ k : Fin C.n, ιI (reflect (M - k) (b k)) * yF C.atInf ^ (k : ℕ) := by
  classical
  have ht : xF C.atInf ≠ 0 := xF_ne_zero C.atInf
  let _ : Invertible (xF C.atInf)⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  rw [hz, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb : ιA (b k) = algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) :=
    (IsScalarTower.algebraMap_apply _ _ _ _)
  have hcomp : (phiInf C : FF C →+* FF C.atInf).comp (algebraMap K (FF C)) = algebraMap K (FF C.atInf) :=
    RingHom.ext fun q => Risch.GC.K.phiInf_rat C q
  have hev : phiInf C (ιA (b k)) = (b k).eval₂ (algebraMap K (FF C.atInf)) (xF C.atInf)⁻¹ := by
    rw [algebraMap_eq_eval₂]
    have := Polynomial.hom_eval₂ (b k) (algebraMap K (FF C)) (phiInf C : FF C →+* FF C.atInf) (xF C)
    rw [hcomp] at this
    rw [← Risch.GC.K.phiInf_xF]
    exact this
  rw [← hb, map_mul, map_pow, Risch.GC.K.phiInf_yF, hE, pow_one, hev, algebraMap_eq_eval₂]
  have hrefl := eval₂_reflect_mul_pow (algebraMap K (FF C.atInf)) (xF C.atInf)⁻¹ (M - k) (b k)
    (by have := hM k; omega)
  have hinv : ⅟((xF C.atInf)⁻¹) = xF C.atInf := by
    rw [invOf_eq_inv, inv_inv]
  rw [hinv] at hrefl
  have hsplit : xF C.atInf ^ M = xF C.atInf ^ (M - k) * xF C.atInf ^ (k : ℕ) := by
    rw [← pow_add]; congr 1; have := hM k; omega
  have key : (b k).eval₂ (algebraMap K (FF C.atInf)) (xF C.atInf)⁻¹ * xF C.atInf ^ (M - k) =
      (reflect (M - k) (b k)).eval₂ (algebraMap K (FF C.atInf)) (xF C.atInf) := by
    rw [← hrefl, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
  rw [hsplit, ← key, mul_pow, inv_pow]
  field_simp

end Risch.AlgC.M4.P7
