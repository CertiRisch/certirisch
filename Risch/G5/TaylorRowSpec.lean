import Risch.G5.PowSer

/-!
# ADR 0038 P7, part 2: `taylorRow` is the Taylor expansion of `ω_{ij}` on sheet `0`

`taylorRow_spec`: on the branch `Y₀` (`Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A`, `Y₀·Y⁻¹ = 1`), entry `k < K`
of `taylorRow n f x_A y_A K (i, j)` is the coefficient `k` of `(x_A + t)ⁱ·Y₀^{−j}`.
(`shiftC` is Taylor's formula; `powSer` computes `(f(x_A + t)/f(x_A))^{−j/n}`, which is
`y_Aʲ·Y₀^{−j}` by the differential equation, `powSer_spec`; `sMul` is the product.)
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

lemma sget_map_range (g : ℕ → ℚ) (K k : ℕ) (hk : k < K) :
    sget ((List.range K).map g) k = g k := by
  rw [sget, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

lemma sget_map_zero (g : ℚ → ℚ) (hg : g 0 = 0) (l : List ℚ) (k : ℕ) : sget (l.map g) k = g (sget l k) := by
  unfold sget
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega), hg]

lemma list_sum_range (h : ℕ → ℚ) (n : ℕ) : ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i :=
  rfl

/-- `shiftC` is Taylor's formula. -/
lemma sget_shiftC (g : PQ) (a : ℚ) (K k : ℕ) (hk : k < K) :
    sget (shiftC g a K) k = ((CPolynomial.toPoly g).comp (X + Polynomial.C a)).coeff k := by
  rw [shiftC, sget_map_range _ _ _ hk, list_sum_range, comp, eval₂_eq_sum_range, finsetSum_coeff,
    CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, CPolynomial.coeff_toPoly]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma map_comp_shift (q : ℚ[X]) (xA : ℚ) :
    (q.map (algebraMap ℚ ℚ_[p])).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) =
      (q.comp (X + Polynomial.C xA)).map (algebraMap ℚ ℚ_[p]) := by
  rw [map_comp, Polynomial.map_add, map_X, map_C, eq_ratCast]

lemma coeff_shHom (xA : ℚ) (q : ℚ[X]) (k : ℕ) :
    PowerSeries.coeff k (shHom (p := p) xA q) = (((q.comp (X + Polynomial.C xA)).coeff k : ℚ) : ℚ_[p]) := by
  rw [shHom_apply, Polynomial.coeff_coe, map_comp_shift, coeff_map, eq_ratCast]

/-- `sMul` is the product (below `K`). -/
lemma sget_sMul (K : ℕ) (a b : List ℚ) (k : ℕ) (hk : k < K) :
    sget (sMul K a b) k = ∑ i ∈ Finset.range (k + 1), sget a i * sget b (k - i) := by
  rw [sMul, sget_map_range _ _ _ hk, list_sum_range]

/-- **`taylorRow` is the Taylor expansion of `(x_A + t)ⁱ·Y₀^{−j}`.** -/
theorem taylorRow_spec (n : ℕ) (hn : 1 ≤ n) (f : PQ) (xA yA : ℚ) (hy : yA ≠ 0)
    (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p])) (hYi : Y₀ * Yinv = 1) (K : ℕ)
    (i j : ℕ) :
    ∀ k < K, (((sget (taylorRow n f xA yA K (i, j)) k : ℚ)) : ℚ_[p]) =
      PowerSeries.coeff k (shHom xA ((X : ℚ[X]) ^ i) * Yinv ^ j) := by
  intro k hk
  have hK : 1 ≤ K := by omega
  set fA := f.eval xA with hfA
  have hfy : yA ^ n = (CPolynomial.toPoly f).eval xA := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPoly, eval_map, ← eq_ratCast (algebraMap ℚ ℚ_[p]) xA, eval₂_at_apply, eq_ratCast] at h
    exact_mod_cast h
  have hfA0 : (fA : ℚ) ≠ 0 := by
    rw [hfA, CPolynomial.eval_toPoly, ← hfy]; exact pow_ne_zero _ hy
  have hyA : ((yA : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hy
  -- the series `F = f(x_A + t)/f(x_A)` and `G = y_Aʲ·Y₀^{−j}`
  set Fs : PowerSeries ℚ_[p] := PowerSeries.C ((fA : ℚ_[p])⁻¹) * Y₀ ^ n with hFs
  set G : PowerSeries ℚ_[p] := PowerSeries.C ((yA : ℚ_[p]) ^ j) * Yinv ^ j with hG
  have hYinv0 : PowerSeries.constantCoeff Yinv = (yA : ℚ_[p])⁻¹ := by
    have := congrArg PowerSeries.constantCoeff hYi
    rw [map_mul, map_one, hY0] at this
    exact eq_inv_of_mul_eq_one_right this
  have hFlist : ∀ m ≤ K - 1, ((sget ((shiftC f xA K).map (· / fA)) m : ℚ) : ℚ_[p]) =
      PowerSeries.coeff m Fs := by
    intro m hm
    rw [sget_map_zero _ (by simp), sget_shiftC _ _ _ _ (by omega), hFs, hY, shiftQp,
      PowerSeries.coeff_C_mul, Polynomial.coeff_coe, qpPoly, map_comp_shift, coeff_map,
      Rat.cast_div, div_eq_mul_inv, mul_comm, eq_ratCast (algebraMap ℚ ℚ_[p])]
  have hF0 : PowerSeries.coeff 0 Fs = 1 := by
    rw [hFs, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hY0,
      ← Rat.cast_pow, hfy, ← CPolynomial.eval_toPoly, ← hfA]
    exact inv_mul_cancel₀ (by exact_mod_cast hfA0)
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    rw [hG, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      hYinv0, ← mul_pow, mul_inv_cancel₀ hyA, one_pow]
  -- the differential equation `F·G′ = (−j/n)·F′·G`
  have hdYi : PowerSeries.derivative Yinv = -(Yinv ^ 2 * PowerSeries.derivative Y₀) := by
    have h := congrArg PowerSeries.derivative hYi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination Yinv * h - PowerSeries.derivative Yinv * hYi
  have hode : Fs * PowerSeries.derivative G =
      PowerSeries.C ((-(j : ℚ) / n : ℚ) : ℚ_[p]) * PowerSeries.derivative Fs * G := by
    have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hFs, hG, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_C, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow, hdYi]
    have hC : PowerSeries.C ((-(j : ℚ) / n : ℚ) : ℚ_[p]) * (n : PowerSeries ℚ_[p]) = -(j : PowerSeries ℚ_[p]) := by
      rw [show (n : PowerSeries ℚ_[p]) = PowerSeries.C (n : ℚ_[p]) by simp,
        show (j : PowerSeries ℚ_[p]) = PowerSeries.C (j : ℚ_[p]) by simp, ← map_mul, ← map_neg]
      congr 1; push_cast; field_simp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hYY : Y₀ ^ (n' + 1) * Yinv ^ 2 = Y₀ ^ n' * Yinv := by
      rw [pow_succ, sq]; linear_combination (Y₀ ^ n' * Yinv) * hYi
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      linear_combination (-(((j + 1 : ℕ) : PowerSeries ℚ_[p])) * PowerSeries.C ((fA : ℚ_[p])⁻¹) *
        PowerSeries.C ((yA : ℚ_[p]) ^ (j + 1)) * PowerSeries.derivative Y₀ * Yinv ^ j) * hYY +
        (-(PowerSeries.C ((fA : ℚ_[p])⁻¹)) * PowerSeries.C ((yA : ℚ_[p]) ^ (j + 1)) * Y₀ ^ n' *
          PowerSeries.derivative Y₀ * Yinv ^ (j + 1)) * hC
  have hpow := powSer_spec (K := ℚ_[p]) (-(j : ℚ) / n) ((shiftC f xA K).map (· / fA)) Fs G (K - 1)
    hFlist hF0 hG0 hode
  rw [Nat.sub_add_cancel hK] at hpow
  -- the product
  simp only [taylorRow]
  rw [sget_sMul _ _ _ _ hk, Rat.cast_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.1 ha
  have hxi : sget (shiftC (pX ^ i) xA K) a = (((X : ℚ[X]) ^ i).comp (X + Polynomial.C xA)).coeff a := by
    rw [sget_shiftC _ _ _ _ (by omega)]
    simp only [pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  rw [Rat.cast_mul, hxi, coeff_shHom, sget_map_zero _ (by simp), Rat.cast_mul, hpow (k - a) (by omega),
    hG, PowerSeries.coeff_C_mul, Rat.cast_pow, Rat.cast_inv]
  congr 1
  rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hyA, one_pow, one_mul]

end Risch.G5
