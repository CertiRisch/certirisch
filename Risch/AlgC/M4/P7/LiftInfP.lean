import Risch.AlgC.M4.P7.LiftP
import Risch.AlgC.M4.P6.InfLink
import Risch.AlgC.M4.P6.AtInf
import Risch.AlgC.M4.Chart
import Risch.AlgC.M4.P6.RedRowsP
import Risch.AlgC.M4.GoodRed
import Risch.AlgC.M4.P7.EqDAP
import Risch.GC.K.PrinComplete

/-!
# ADR 0062 P7 (A2, step 2): orders at the points at infinity are valuations

On P (`infExp = 1`), `t = 1/x` and `w = y/x` on `C.atInf`. For `z = Σ bₖ yᵏ` with weights `deg bₖ + k ≤ M`,
`t^M·φ(z) = Σ reflect_{M−k}(bₖ)(t)·wᵏ` (`inRK_phiInf`, Mathlib's `eval₂_reflect_mul_pow`). So the order of `z` at
a point `.inr u` over a place at infinity `w` (`ordInfDatum`, read along the branch of `F*` at `(0, u)`) is the
valuation, through the finite bridge on `C.atInf` at `(0, u)` (`ordAff_val_fin`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (ordInfDatum)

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

section Bridge

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

theorem inRK_of_sum {D : Curve K} [Fact (Irreducible D.toPolyK)] (z : FF D) (b : Fin D.n → K[X])
    (h : z = ∑ k : Fin D.n, algebraMap (Polynomial K) (FF D) (b k) * yF D ^ (k : ℕ)) : InRK D z b := by
  rw [InRK, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply]

/-- **Orders at the points at infinity are valuations** (P). -/
theorem ordInf_val (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmI : SmoothCp (bivσ σ C.atInf.toPoly))
    (w : InfPlace C) (u : 𝕂) (hP : OverPlσP (embσ σ) C (.inr w) (.inr u)) (z : FF C) (b : Fin C.n → K[X])
    (hz : InRK C z b) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (M : ℕ) (hM : ∀ k : Fin C.n, (b k).natDegree + k ≤ M)
    (m : ℤ) :
    ordInfDatum (infDatumP C.n (C.toPoly.map (mapRingHom (embσ σ)))) (fun k => (b k).map (embσ σ)) u = m ↔
      Place.val C (.inr w) z = WithZero.exp (-m) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  have hE := Risch.AlgC.M4.infExp_eq_one C hC hsq
  have hat : C.atInf.toPoly = Fst C.n C.toPoly := atInf_toPoly C hC hE
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
  set t := xF C.atInf with htdef
  set bs : Fin C.atInf.n → K[X] := fun k => reflect (M - k) (b k) with hbs
  set φ := embσ σ
  set Fσ := C.toPoly.map (mapRingHom φ) with hFσ
  -- `t^M·φ(z)` on `C.atInf`
  have hzs : InRK C.atInf (phiInf C z * t ^ M) bs := inRK_of_sum _ _ (phiInf_mul_pow C hE z b hz M hM)
  have hbsi : ∀ k j, ‖σ ((bs k).coeff j)‖ ≤ 1 := fun k j => by
    rw [hbs, coeff_reflect]; exact hb k _
  have hintI : ∀ i j, ‖σ ((C.atInf.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => by
    rw [hat, coeff_Fst]
    split_ifs
    · rw [coeff_reflect]; exact hint _ _
    · simp
  have hPI : OverPlσP φ C.atInf (.inl w.1) (.inl (0, u)) := (overPlσP_inf_iff_P φ C hC hsq w u).1 hP
  have hbr : ∀ m' : ℕ, ordAff (C.atInf.toPoly.map (mapRingHom φ)) ((bivOfVec bs).map (mapRingHom φ)) 0 u = m' ↔
      w.1.valuation (FF C.atInf) (phiInf C z * t ^ M) = WithZero.exp (-(m' : ℤ)) :=
    fun m' => ordAff_val_fin σ C.atInf hintI hsmI w.1 0 u hPI (phiInf C z * t ^ M) bs hzs hbsi m'
  -- the curve at infinity over `𝕂`, and its branch at `(0, u)`
  have hFI : C.atInf.toPoly.map (mapRingHom φ) = Fst C.n Fσ := by rw [hat, Fst_map]
  have htop : (topF C.n Fσ).Separable := by rw [hFσ, topF_mapP]; exact hsq.map
  have hu : (topF C.n Fσ).IsRoot u := by
    have := hPI.1
    rw [hFI, evalAt, Fst_map_eval_zero] at this
    exact this
  have hdu : evalAt (derivative (Fst C.n Fσ)) 0 u ≠ 0 := by
    rw [evalAt, ← derivative_map, Fst_map_eval_zero]
    exact Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) htop hu
  -- `ordInfDatum` is the order along that branch, shifted by `M`
  have hMσ : ∀ k : Fin C.n, ((b k).map φ).natDegree + k ≤ M := fun k =>
    (Nat.add_le_add_right (natDegree_map_le) _).trans (hM k)
  have hinf := ordInf_eq C.n Fσ u M (fun k => (b k).map φ) hMσ
  have hvs : vStar M (fun k => (b k).map φ) (brInf C.n Fσ u) =
      (shiftX ((bivOfVec bs).map (mapRingHom φ)) 0).eval (brY (Fst C.n Fσ) 0 u) := by
    rw [vStar, brInf, shiftX_eval, bivOfVec, Polynomial.map_sum, evalSerL]
    simp only [Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom, eval_finset_sum, eval_monomial,
      map_zero, zero_add, hbs, reflect_map]
    rfl
  have hordA : ordAff (C.atInf.toPoly.map (mapRingHom φ)) ((bivOfVec bs).map (mapRingHom φ)) 0 u =
      (vStar M (fun k => (b k).map φ) (brInf C.n Fσ u)).order := by
    rw [hFI, ordAff_eq_order _ _ 0 u hdu, hvs]
  -- `v_w(t) = exp(−1)`
  have hvt : w.1.valuation (FF C.atInf) t = WithZero.exp (-1) := by
    have hzt : InRK C.atInf t (vecX C.atInf.n X) := by
      have := inRK_vecX C.atInf hn X
      rwa [← IsScalarTower.algebraMap_apply, ← Risch.GC.K.xF_eq_algebraMap] at this
    have hti : ∀ k j, ‖σ ((vecX C.atInf.n (X : K[X]) k).coeff j)‖ ≤ 1 := fun k j => by
      unfold vecX; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    have h1 := (ordAff_val_fin σ C.atInf hintI hsmI w.1 0 u hPI t _ hzt hti 1).1
    rw [Nat.cast_one] at h1
    refine h1 ?_
    rw [bivOfVec_vecX C.atInf.n hn, Polynomial.map_C, hFI]
    have hf0 : (Fst C.n Fσ).map (evalRingHom 0) ≠ 0 := by
      rw [Fst_map_eval_zero]; exact htop.ne_zero
    rw [ordAff_C _ _ 0 u (by rw [evalAt, Fst_map_eval_zero]; exact hu) (Or.inr hdu) hf0
      (by simp [X_ne_zero]), Fst_map_eval_zero]
    have hm1 : (topF C.n Fσ).rootMultiplicity u = 1 :=
      le_antisymm (rootMultiplicity_le_one_of_separable htop u) ((rootMultiplicity_pos htop.ne_zero).2 hu)
    rw [hm1, coe_mapRingHom, Polynomial.map_X, show (X : 𝕂[X]) = X - Polynomial.C 0 by simp,
      rootMultiplicity_X_sub_C_self]
    simp
  -- combine
  have hPv : Place.val C (.inr w) z = w.1.valuation (FF C.atInf) (phiInf C z) := rfl
  have hprod : w.1.valuation (FF C.atInf) (phiInf C z * t ^ M) =
      w.1.valuation (FF C.atInf) (phiInf C z) * WithZero.exp (-(M : ℤ)) := by
    rw [Valuation.map_mul, Valuation.map_pow, hvt, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
  rw [hinf, hPv]
  constructor
  · intro h
    induction ho : (vStar M (fun k => (b k).map φ) (brInf C.n Fσ u)).order using ENat.recTopCoe with
    | top =>
      rw [ho, show Risch.G5.ofENat ⊤ = ⊤ from rfl] at h
      simp at h
    | coe o =>
      rw [ho, show Risch.G5.ofENat (o : ℕ∞) = ((o : ℤ) : WithTop ℤ) from rfl] at h
      have h2 : ((o : ℤ) - M : ℤ) = m := by exact_mod_cast h
      have hv := (hbr o).1 (by rw [hordA, ho])
      rw [hprod] at hv
      rw [(eq_mul_inv_iff_mul_eq₀ WithZero.exp_ne_zero).2 hv, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
      congr 1; omega
  · intro h
    have hle : w.1.valuation (FF C.atInf) (phiInf C z * t ^ M) ≤ 1 := by
      rw [phiInf_mul_pow C hE z b hz M hM]
      refine Valuation.map_sum_le _ fun k _ => ?_
      rw [Valuation.map_mul, Valuation.map_pow]
      refine mul_le_one' (val_poly_le_one w.1 _) (pow_le_one' ?_ _)
      rw [show yF C.atInf = algebraMap (OC C.atInf) (FF C.atInf) (yOC C.atInf) from rfl,
        HeightOneSpectrum.valuation_of_algebraMap]
      exact w.1.intValuation_le_one _
    rw [hprod, h, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    have hv : w.1.valuation (FF C.atInf) (phiInf C z * t ^ M) = WithZero.exp (-(((m + M).toNat : ℕ) : ℤ)) := by
      rw [hprod, h, ← WithZero.exp_add]; congr 1; omega
    have hord := (hbr (m + M).toNat).2 hv
    rw [hordA] at hord
    rw [hord, show Risch.G5.ofENat (((m + M).toNat : ℕ) : ℕ∞) = ((((m + M).toNat : ℕ) : ℤ) : WithTop ℤ) from rfl]
    have h3 : ((((m + M).toNat : ℕ) : ℤ) - M : ℤ) = m := by omega
    exact_mod_cast h3

end Bridge

end Risch.AlgC.M4.P7
