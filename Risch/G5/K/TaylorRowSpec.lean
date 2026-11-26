import Risch.G5.K.PowSer
import Risch.G5.TaylorRowSpec

/-!
# K0-3 step 5: ADR 0038 P7, part 2 over `K`: `taylorRowK` is the Taylor expansion on sheet `0`

`taylorRow_specσ`: `main`'s `taylorRow_spec` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]`
(class σ (kind 1), for every `σ₀`; `shHomσ`, `shiftQpσ`; the exponent `−j/n` is read in `K`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {p : ℕ} [Fact p.Prime]

lemma sget_map_zeroK (g : K → K) (hg : g 0 = 0) (l : List K) (k : ℕ) :
    sgetK (l.map g) k = g (sgetK l k) := by
  unfold sgetK
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega), hg]

lemma list_sum_rangeK (h : ℕ → K) (n : ℕ) :
    ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i := rfl

/-- `shiftCK` is Taylor's formula. -/
lemma sget_shiftCK (g : Poly K) (a : K) (Kc k : ℕ) (hk : k < Kc) :
    sgetK (shiftCK g a Kc) k = ((CPolynomial.toPoly g).comp (X + Polynomial.C a)).coeff k := by
  rw [shiftCK, sget_range_mapK _ _ _ hk, list_sum_rangeK, comp, eval₂_eq_sum_range, finsetSum_coeff,
    CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, CPolynomial.coeff_toPoly]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma map_comp_shiftσ (σ₀ : K →+* ℚ_[p]) (q : K[X]) (xA : K) :
    (q.map σ₀).comp (X + Polynomial.C (σ₀ xA)) = (q.comp (X + Polynomial.C xA)).map σ₀ := by
  rw [map_comp, Polynomial.map_add, map_X, map_C]

lemma coeff_shHomσ (σ₀ : K →+* ℚ_[p]) (xA : K) (q : K[X]) (k : ℕ) :
    PowerSeries.coeff k (shHomσ σ₀ xA q) = σ₀ ((q.comp (X + Polynomial.C xA)).coeff k) := by
  rw [shHomσ_apply, Polynomial.coeff_coe, map_comp_shiftσ, coeff_map]

/-- `sMulK` is the product (below `Kc`). -/
lemma sget_sMulK (Kc : ℕ) (a b : List K) (k : ℕ) (hk : k < Kc) :
    sgetK (sMulK Kc a b) k = ∑ i ∈ Finset.range (k + 1), sgetK a i * sgetK b (k - i) := by
  rw [sMulK, sget_range_mapK _ _ _ hk, list_sum_rangeK]

/-- **`taylorRowK` is the Taylor expansion of `(x_A + t)ⁱ·Y₀^{−j}`**, through `σ₀`. -/
theorem taylorRow_specσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (hn : 1 ≤ n) (f : Poly K) (xA yA : K)
    (hy : yA ≠ 0) (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA) (hYi : Y₀ * Yinv = 1) (Kc : ℕ)
    (i j : ℕ) :
    ∀ k < Kc, σ₀ (sgetK (taylorRowK n f xA yA Kc (i, j)) k) =
      PowerSeries.coeff k (shHomσ σ₀ xA ((X : K[X]) ^ i) * Yinv ^ j) := by
  intro k hk
  have hK : 1 ≤ Kc := by omega
  set fA := f.eval xA with hfA
  have hfy : σ₀ yA ^ n = σ₀ ((CPolynomial.toPoly f).eval xA) := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQpσ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPolyσ, eval_map, eval₂_at_apply] at h
    exact h
  have hfy' : yA ^ n = (CPolynomial.toPoly f).eval xA := σ₀.injective (by rw [map_pow]; exact hfy)
  have hfA0 : (fA : K) ≠ 0 := by
    rw [hfA, CPolynomial.eval_toPoly, ← hfy']; exact pow_ne_zero _ hy
  have hyA : σ₀ yA ≠ 0 := (map_ne_zero σ₀).2 hy
  -- the series `F = f(x_A + t)/f(x_A)` and `G = y_Aʲ·Y₀^{−j}`
  set Fs : PowerSeries ℚ_[p] := PowerSeries.C ((σ₀ fA)⁻¹) * Y₀ ^ n with hFs
  set G : PowerSeries ℚ_[p] := PowerSeries.C (σ₀ yA ^ j) * Yinv ^ j with hG
  have hYinv0 : PowerSeries.constantCoeff Yinv = (σ₀ yA)⁻¹ := by
    have := congrArg PowerSeries.constantCoeff hYi
    rw [map_mul, map_one, hY0] at this
    exact eq_inv_of_mul_eq_one_right this
  have hFlist : ∀ m ≤ Kc - 1, σ₀ (sgetK ((shiftCK f xA Kc).map (· / fA)) m) =
      PowerSeries.coeff m Fs := by
    intro m hm
    rw [sget_map_zeroK _ (by simp), sget_shiftCK _ _ _ _ (by omega), hFs, hY, shiftQpσ,
      PowerSeries.coeff_C_mul, Polynomial.coeff_coe, qpPolyσ, map_comp_shiftσ, coeff_map,
      map_div₀, div_eq_mul_inv, mul_comm]
  have hF0 : PowerSeries.coeff 0 Fs = 1 := by
    rw [hFs, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hY0,
      hfy, ← CPolynomial.eval_toPoly, ← hfA]
    exact inv_mul_cancel₀ ((map_ne_zero σ₀).2 hfA0)
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    rw [hG, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      hYinv0, ← mul_pow, mul_inv_cancel₀ hyA, one_pow]
  -- the differential equation `F·G′ = (−j/n)·F′·G`
  have hdYi : PowerSeries.derivative Yinv = -(Yinv ^ 2 * PowerSeries.derivative Y₀) := by
    have h := congrArg PowerSeries.derivative hYi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination Yinv * h - PowerSeries.derivative Yinv * hYi
  have hode : Fs * PowerSeries.derivative G =
      PowerSeries.C (σ₀ (-(j : K) / n)) * PowerSeries.derivative Fs * G := by
    have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hFs, hG, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_C, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow, hdYi]
    have hC : PowerSeries.C (σ₀ (-(j : K) / n)) * (n : PowerSeries ℚ_[p]) =
        -(j : PowerSeries ℚ_[p]) := by
      rw [show (n : PowerSeries ℚ_[p]) = PowerSeries.C (n : ℚ_[p]) by simp,
        show (j : PowerSeries ℚ_[p]) = PowerSeries.C (j : ℚ_[p]) by simp, ← map_mul, ← map_neg]
      congr 1
      rw [map_div₀, map_neg, map_natCast, map_natCast]
      field_simp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hYY : Y₀ ^ (n' + 1) * Yinv ^ 2 = Y₀ ^ n' * Yinv := by
      rw [pow_succ, sq]; linear_combination (Y₀ ^ n' * Yinv) * hYi
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      linear_combination (-(((j + 1 : ℕ) : PowerSeries ℚ_[p])) * PowerSeries.C ((σ₀ fA)⁻¹) *
        PowerSeries.C (σ₀ yA ^ (j + 1)) * PowerSeries.derivative Y₀ * Yinv ^ j) * hYY +
        (-(PowerSeries.C ((σ₀ fA)⁻¹)) * PowerSeries.C (σ₀ yA ^ (j + 1)) * Y₀ ^ n' *
          PowerSeries.derivative Y₀ * Yinv ^ (j + 1)) * hC
  have hpow := powSer_specσ σ₀ (-(j : K) / n) ((shiftCK f xA Kc).map (· / fA)) Fs G (Kc - 1)
    hFlist hF0 hG0 hode
  rw [Nat.sub_add_cancel hK] at hpow
  -- the product
  simp only [taylorRowK]
  rw [sget_sMulK _ _ _ _ hk, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.1 ha
  have hxi : sgetK (shiftCK (pXK ^ i) xA Kc) a =
      (((X : K[X]) ^ i).comp (X + Polynomial.C xA)).coeff a := by
    rw [sget_shiftCK _ _ _ _ (by omega)]
    simp only [pXK, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  rw [map_mul, hxi, coeff_shHomσ, sget_map_zeroK _ (by simp), map_mul, hpow (k - a) (by omega),
    hG, PowerSeries.coeff_C_mul, map_pow σ₀, map_inv₀ σ₀]
  congr 1
  rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hyA, one_pow, one_mul]

end Risch.G5.K
