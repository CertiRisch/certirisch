import Risch.GC.C6.C5c5.NonWeierC

/-!
# ADR 0065 C6-7de-E1 (bridge): L8-C's data under the base change `ι : K →+* K′`

For `ιF : FF C → FF C′` (`C′ = mapC ι C`; `x ↦ x`, `y ↦ y`, `c ↦ ι c`, M2-S7Ke's `exists_bcMapK`):

* `ιF` commutes with the derivations `d/dx` (`map_deriv`): on `K[x]` by `deriv_ιA`; on `y` by differentiating
  `F(x, y) = 0` on both sides (`F_y(x, y) ≠ 0`); on every `z` through `q(x)·z = Q(x, y)` (`exists_biv`), Leibniz,
  and cancelling `q(x) ≠ 0`.
* hence `ιF Wr(xᵃwᵢ*) = Wr(xᵃwᵢ*′)` (`map_wronskian_fHolo`): the trace matrix, its adjugate, `D` and the basis
  elements are coefficientwise images (`trMK_map`, `adjT_map`, `discBK_map`, `map_elemR`, `map_ustar`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (holoIdxC)
open scoped Differential Risch

attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

local notation "tp" => CPolynomial.toPoly

section Lists

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K')

lemma trMK_map (mc : MaxCert K) (n : ℕ) : trMK (CM.mapMC ι mc) n = CM.MM ι (trMK mc n) := by
  simp only [trMK, CM.m3_map, CM.map_pm, CM.sum_LM, CM.lget_LM, ← map_mul, CM.map_LMf]

lemma toMat_MM (A : Mat K) (n : ℕ) : Risch.GC.K.toMat (CM.MM ι A) n = (Risch.GC.K.toMat A n).map (Polynomial.map ι) := by
  ext i j
  simp only [Risch.GC.K.toMat, Matrix.of_apply, Matrix.map_apply, CM.mget_MM, CM.toPoly_pm]

lemma discBK_map (n : ℕ) (mc : MaxCert K) : discBK n (CM.mapMC ι mc) = CM.pm ι (discBK n mc) := by
  rw [discBK, discBK, trMK_map, CM.mdet_MM]

lemma tp_discBK_map (n : ℕ) (mc : MaxCert K) : tp (discBK n (CM.mapMC ι mc)) = (tp (discBK n mc)).map ι := by
  rw [discBK_map, CM.toPoly_pm]

lemma adjT_map (C : Curve K) (mc : MaxCert K) (i j : Fin C.n) :
    adjT (CM.mapC ι C) (CM.mapMC ι mc) i j = (adjT C mc i j).map ι := by
  have h := congrFun (congrFun
    (RingHom.map_adjugate (Polynomial.mapRingHom ι) (Risch.GC.K.toMat (trMK mc C.n) C.n)) i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_mapRingHom] at h
  show (Risch.GC.K.toMat (trMK (CM.mapMC ι mc) C.n) C.n).adjugate i j = _
  rw [adjT, h, trMK_map, toMat_MM]
  rfl

end Lists

section FFPoly

variable {K : Type} [Field K] [DecidableEq K] (C : Curve K)

lemma algFF_C (a : K) : algebraMap K[X] (FF C) (Polynomial.C a) = algebraMap K (FF C) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]

lemma algFF_X : algebraMap K[X] (FF C) X = xF C := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), RatFunc.algebraMap_X, xF]

lemma algFF_rat (p : K[X]) :
    algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (FF C) p :=
  (IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C) p).symm

end FFPoly

section Bridge

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {ι : K →+* K'} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
  {ιF : FF C →+* FF (CM.mapC ι C)}

section Basic

variable (hx : ιF (xF C) = xF (CM.mapC ι C)) (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF (CM.mapC ι C)) (ι c))
include hx hc

/-- `ιF` on `K[x]`: coefficientwise. -/
lemma map_algPoly (p : K[X]) : ιF (algebraMap K[X] (FF C) p) = algebraMap K'[X] (FF (CM.mapC ι C)) (p.map ι) := by
  have h : ιF.comp (algebraMap K[X] (FF C)) = (algebraMap K'[X] (FF (CM.mapC ι C))).comp (Polynomial.mapRingHom ι) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, algFF_C, hc]
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, algFF_X, hx]
  exact congrArg (fun f : K[X] →+* FF (CM.mapC ι C) => f p) h

variable (hy : ιF (yF C) = yF (CM.mapC ι C))
include hy

/-- `ιF (Q(x, y)) = Q^ι(x, y)`. -/
lemma map_biv (Q : K[X][X]) :
    ιF (Q.eval₂ (algebraMap K[X] (FF C)) (yF C)) =
      (Q.map (Polynomial.mapRingHom ι)).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) := by
  rw [Polynomial.hom_eval₂, hy, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => map_algPoly hx hc p

lemma map_FyF : ιF (FyF C) = FyF (CM.mapC ι C) := by
  rw [FyF, FyF, map_biv hx hc hy, AC.toPoly_mapC, Polynomial.derivative_map]

lemma map_deriv_algPoly (p : K[X]) :
    ιF ((algebraMap K[X] (FF C) p)′) = (ιF (algebraMap K[X] (FF C) p))′ := by
  rw [deriv_ιA, map_algPoly hx hc, map_algPoly hx hc, deriv_ιA, Polynomial.derivative_map]

lemma map_deriv_y : ιF ((yF C)′) = (yF (CM.mapC ι C))′ := by
  have h := deriv_biv (C := C) C.toPoly
  rw [Risch.GC.K.eval₂_curve_yF C, Derivation.map_zero] at h
  have h' := deriv_biv (C := CM.mapC ι C) (CM.mapC ι C).toPoly
  rw [Risch.GC.K.eval₂_curve_yF (CM.mapC ι C), Derivation.map_zero] at h'
  have hι := congrArg ιF h
  rw [map_zero, map_add, map_mul, map_biv hx hc hy, map_biv hx hc hy, ← dXL_map,
    ← Polynomial.derivative_map, ← AC.toPoly_mapC] at hι
  have hFy : (derivative (CM.mapC ι C).toPoly).eval₂ (algebraMap K'[X] (FF (CM.mapC ι C))) (yF (CM.mapC ι C)) ≠ 0 := FyF_ne_zero
  apply mul_left_cancel₀ hFy
  linear_combination h' - hι

lemma map_deriv_biv (Q : K[X][X]) :
    ιF ((Q.eval₂ (algebraMap K[X] (FF C)) (yF C))′) = (ιF (Q.eval₂ (algebraMap K[X] (FF C)) (yF C)))′ := by
  rw [deriv_biv, map_add, map_mul, map_biv hx hc hy, map_biv hx hc hy, map_deriv_y hx hc hy, map_biv hx hc hy,
    deriv_biv, dXL_map, Polynomial.derivative_map]

/-- **B1: `ιF` commutes with `d/dx`.** -/
lemma map_deriv (z : FF C) : ιF (z′) = (ιF z)′ := by
  obtain ⟨Q, q, hq, h⟩ := exists_biv z
  have hq0 : ιF (algebraMap K[X] (FF C) q) ≠ 0 :=
    (map_ne_zero ιF).2 fun h0 => hq ((map_eq_zero_iff _ (Risch.GC.K.algebraMap_injective C)).1 h0)
  have e := congrArg (fun w => ιF (w′)) h
  rw [map_deriv_biv hx hc hy, ← h, Derivation.leibniz, map_mul, Derivation.leibniz] at e
  simp only [smul_eq_mul, map_add, map_mul] at e
  rw [map_deriv_algPoly hx hc hy] at e
  exact mul_left_cancel₀ hq0 (add_right_cancel e)

lemma map_iterate_deriv (k : ℕ) (z : FF C) :
    ιF ((fun w : FF C => w′)^[k] z) = (fun w : FF (CM.mapC ι C) => w′)^[k] (ιF z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_deriv hx hc hy]

lemma map_wronskianD {g : ℕ} (h : Fin g → FF C) :
    ιF (Risch.AlgC.M2.wronskianD h) = Risch.AlgC.M2.wronskianD (fun i => ιF (h i)) := by
  rw [Risch.AlgC.M2.wronskianD, Risch.AlgC.M2.wronskianD, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_iterate_deriv hx hc hy]

end Basic

variable (hx : ιF (xF C) = xF (CM.mapC ι C)) (hy : ιF (yF C) = yF (CM.mapC ι C))
  (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF (CM.mapC ι C)) (ι c))
include hx hy hc

lemma map_elemR (B : OrderBasis K) (j : Fin C.n) : ιF (B.elemR C j) = (CM.mapB ι B).elemR (CM.mapC ι C) j := by
  simp only [OrderBasis.elemR, map_inv₀, algFF_rat, map_mul, map_sum, map_pow, map_algPoly hx hc, hy, CM.mapB,
    CM.getD_LM, CM.lget_LM, CM.toPoly_pm]
  rfl

lemma map_ustar (B : OrderBasis K) (mc : MaxCert K) (i : Fin C.n) :
    ιF (ustar C B mc i) = ustar (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) i := by
  unfold ustar
  rw [map_mul, map_inv₀, map_algPoly hx hc, tp_discBK_map, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_algPoly hx hc, map_elemR hx hy hc, adjT_map]

/-- **B2.** -/
lemma map_fHolo (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (r : Fin (holoIdxC C.n δ).length) :
    ιF (fHolo C B mc δ r) = fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ r := by
  simp only [fHolo, map_mul, map_pow, hx]
  congr 1
  split_ifs with h1 h2 h2
  · exact map_ustar hx hy hc B mc ⟨_, h1⟩
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact map_zero _

/-- **B3.** -/
lemma map_wronskian_fHolo (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) :
    ιF (Risch.AlgC.M2.wronskianD (fHolo C B mc δ)) =
      Risch.AlgC.M2.wronskianD (fHolo (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ) := by
  rw [map_wronskianD hx hc hy]
  congr 1
  funext r
  exact map_fHolo hx hy hc B mc δ r

end Bridge

end Risch.GC.C5c.OverK
