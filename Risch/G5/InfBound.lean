import Risch.G5.SheetZero2

/-!
# ADR 0038 P4, part 14: the weighted degree at infinity

At an infinite place `w`, `v_w(x) > 1` (`x⁻¹ = t` lies in `w`), a nonzero constant has value `1`, so
`v_w(b(x)) = v_w(x)^{deg b}`; `v_w(y)ⁿ = v_w(x)^{deg f}`. With `gcd(n, deg f) = 1` the terms
`b_j(x)·yʲ` of `z ∈ R` have distinct values, so `v_w(z)` is the largest of them. Hence
`v_w(z) ≤ v_w(x)^M` gives `n·deg b_j + j·deg f ≤ n·M` for every `b_j ≠ 0` (`inf_wdeg`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The valuation at an infinite place, as a valuation on `FF C`. -/
noncomputable def vInf (w : InfPlace C) : Valuation (FF C) (WithZero (Multiplicative ℤ)) :=
  (w.1.valuation (FF C.atInf)).comap (phiInf C : FF C →+* FF C.atInf)

lemma vInf_apply (w : InfPlace C) (z : FF C) : vInf C w z = Place.val C (.inr w) z := rfl

lemma vInf_ratCast (w : InfPlace C) (q : ℚ) (hq : q ≠ 0) : vInf C w (q : FF C) = 1 := by
  have h : ∀ r : ℚ, vInf C w (r : FF C) ≤ 1 := by
    intro r
    rw [vInf, Valuation.comap_apply, map_ratCast]
    have : ((r : ℚ) : FF C.atInf) = algebraMap (OC C.atInf) (FF C.atInf)
        (algebraMap ℚ[X] (OC C.atInf) (Polynomial.C r)) := by
      rw [← IsScalarTower.algebraMap_apply]
      exact (map_ratCast ((algebraMap ℚ[X] (FF C.atInf)).comp Polynomial.C) r).symm
    rw [this]; exact w.1.valuation_le_one _
  refine le_antisymm (h q) ?_
  set ρ : ℚ →+* FF C := (algebraMap ℚ[X] (FF C)).comp Polynomial.C
  have hρ : ∀ r : ℚ, ((r : ℚ) : FF C) = ρ r := fun r => (map_ratCast ρ r).symm
  have h1 : vInf C w (q : FF C) * vInf C w ((q⁻¹ : ℚ) : FF C) = 1 := by
    rw [hρ, hρ, ← map_mul, ← map_mul ρ, mul_inv_cancel₀ hq, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
    _ ≤ vInf C w (q : FF C) * 1 := mul_le_mul_right (h _) _
    _ = _ := mul_one _

lemma xF_atInf_eq : xF C.atInf = algebraMap (OC C.atInf) (FF C.atInf)
    (algebraMap ℚ[X] (OC C.atInf) Polynomial.X) := by
  rw [← IsScalarTower.algebraMap_apply, xF, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ),
    RatFunc.algebraMap_X]

lemma one_lt_vInf_xF (w : InfPlace C) : 1 < vInf C w (xF C) := by
  rw [vInf, Valuation.comap_apply]
  change 1 < (w.1.valuation (FF C.atInf)) (phiInf C (xF C))
  rw [phiInf_xF, map_inv₀]
  have hlt : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
    rw [xF_atInf_eq]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have hne : w.1.valuation (FF C.atInf) (xF C.atInf) ≠ 0 := by
    rw [Valuation.ne_zero_iff, xF]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) (FF C.atInf)).injective).2 RatFunc.X_ne_zero
  set a := w.1.valuation (FF C.atInf) (xF C.atInf)
  by_contra hle
  rw [not_lt] at hle
  have : a * a⁻¹ < 1 := by
    calc a * a⁻¹ ≤ a * 1 := mul_le_mul_right hle _
      _ = a := mul_one _
      _ < 1 := hlt
  rw [mul_inv_cancel₀ hne] at this
  exact lt_irrefl _ this

lemma vInf_xF_ne_zero (w : InfPlace C) : vInf C w (xF C) ≠ 0 :=
  ne_of_gt (lt_trans zero_lt_one (one_lt_vInf_xF C w))

lemma ιA_eq_sum (b : ℚ[X]) :
    ιA b = ∑ i ∈ Finset.range (b.natDegree + 1), ((b.coeff i : ℚ) : FF C) * xF C ^ i := by
  conv_lhs => rw [b.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  · exact map_ratCast ((algebraMap ℚ[X] (FF C)).comp Polynomial.C) _

/-- **A polynomial's value at infinity.** -/
lemma vInf_poly (w : InfPlace C) (b : ℚ[X]) (hb : b ≠ 0) :
    vInf C w (ιA b) = vInf C w (xF C) ^ b.natDegree := by
  classical
  have h1 := one_lt_vInf_xF C w
  have hlc : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hb
  rw [ιA_eq_sum, Valuation.map_sum_eq_of_lt _ (Finset.self_mem_range_succ _)]
  · rw [map_mul, map_pow, vInf_ratCast C w _ hlc, one_mul]
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    have hlt : i < b.natDegree := by omega
    rw [map_mul, map_mul, map_pow, map_pow, vInf_ratCast C w _ hlc, one_mul]
    have hle : vInf C w ((b.coeff i : ℚ) : FF C) * vInf C w (xF C) ^ i ≤ vInf C w (xF C) ^ i := by
      by_cases hc : b.coeff i = 0
      · rw [hc, Rat.cast_zero, map_zero, zero_mul]; exact zero_le
      · rw [vInf_ratCast C w _ hc, one_mul]
    exact lt_of_le_of_lt hle (pow_lt_pow_right₀ h1 hlt)

lemma yF_pow_n {f : PQ} (hf : superF C = some f) : yF C ^ C.n = ιA (CPolynomial.toPoly f) := by
  have h := aeval_yF_toPoly C
  rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  exact h

/-- **The weighted degree at infinity.** -/
theorem inf_wdeg (f : PQ) (hf : superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (w : InfPlace C) (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (M : ℕ)
    (hval : Place.val C (.inr w) z ≤ Place.val C (.inr w) (xF C) ^ M) :
    ∀ j : Fin C.n, b j ≠ 0 → C.n * (b j).natDegree + (j : ℕ) * f.natDegree ≤ C.n * M := by
  classical
  rw [← vInf_apply, ← vInf_apply] at hval
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    rw [CPolynomial.natDegree_toPoly, h0, natDegree_zero] at hdf
    omega
  -- logarithms
  set a : ℤ := WithZero.log (vInf C w (xF C)) with hadef
  have hxa : vInf C w (xF C) = WithZero.exp a := (WithZero.exp_log (vInf_xF_ne_zero C w)).symm
  have ha : 0 < a := by
    have := one_lt_vInf_xF C w
    rw [hxa, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    exact this
  have hpoly : ∀ g : ℚ[X], g ≠ 0 → vInf C w (ιA g) = WithZero.exp ((g.natDegree : ℤ) * a) := by
    intro g hg
    rw [vInf_poly C w g hg, hxa, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hy0 : vInf C w (yF C) ≠ 0 := by
    intro h0
    have := congrArg (vInf C w) (yF_pow_n C hf)
    rw [map_pow, h0, zero_pow (by omega), hpoly _ hf0] at this
    exact WithZero.exp_ne_zero this.symm
  set c : ℤ := WithZero.log (vInf C w (yF C)) with hcdef
  have hyc : vInf C w (yF C) = WithZero.exp c := (WithZero.exp_log hy0).symm
  have hnc : (C.n : ℤ) * c = (f.natDegree : ℤ) * a := by
    have := congrArg (vInf C w) (yF_pow_n C hf)
    rw [map_pow, hyc, hpoly _ hf0, ← WithZero.exp_nsmul, nsmul_eq_mul,
      ← CPolynomial.natDegree_toPoly] at this
    exact WithZero.exp_injective this
  -- the terms
  set T : Fin C.n → FF C := fun k => ιA (b k) * yF C ^ (k : ℕ) with hT
  have hzT : z = ∑ k, T k := by
    rw [hz]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT, ← IsScalarTower.algebraMap_apply]
  set g : Fin C.n → ℤ := fun k => (C.n : ℤ) * (b k).natDegree + (k : ℕ) * f.natDegree with hg
  have hTv : ∀ k, b k ≠ 0 → (C.n : ℤ) * WithZero.log (vInf C w (T k)) = g k * a := by
    intro k hk
    rw [hT, map_mul, map_pow, hpoly _ hk, hyc, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      WithZero.log_exp, nsmul_eq_mul, hg]
    linear_combination (k : ℤ) * hnc
  have hTv' : ∀ k, b k ≠ 0 → vInf C w (T k) ≠ 0 := by
    intro k hk
    rw [hT, map_mul, map_pow, hpoly _ hk, hyc]
    exact mul_ne_zero WithZero.exp_ne_zero (pow_ne_zero _ WithZero.exp_ne_zero)
  have hT0 : ∀ k, b k = 0 → T k = 0 := by
    intro k hk; rw [hT]; simp only [hk, map_zero, zero_mul]
  -- distinct weights
  have hginj : ∀ j k, g j = g k → j = k := by
    intro j k hjk
    simp only [hg] at hjk
    have hd : (C.n : ℤ) ∣ ((j : ℕ) - (k : ℕ) : ℤ) := by
      have h1 : (C.n : ℤ) ∣ (((j : ℕ) - (k : ℕ) : ℤ)) * f.natDegree :=
        ⟨(b k).natDegree - (b j).natDegree, by linear_combination hjk⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hgcd)).dvd_of_dvd_mul_right h1
    have := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  -- the largest term
  intro j hj
  set J := Finset.univ.filter fun k => b k ≠ 0 with hJ
  have hjJ : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  obtain ⟨k₀, hk₀J, hk₀⟩ := J.exists_max_image g ⟨j, hjJ⟩
  have hbk₀ : b k₀ ≠ 0 := (Finset.mem_filter.1 hk₀J).2
  have hzv : vInf C w z = vInf C w (T k₀) := by
    rw [hzT, Valuation.map_sum_eq_of_lt _ (Finset.mem_univ k₀)]
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
    by_cases hbk : b k = 0
    · rw [hT0 k hbk, map_zero]
      exact zero_lt_iff.2 (hTv' k₀ hbk₀)
    · have hlt : g k < g k₀ := lt_of_le_of_ne (hk₀ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbk⟩))
        (fun h => hk.2 (hginj _ _ h))
      rw [← WithZero.exp_log (hTv' k hbk), ← WithZero.exp_log (hTv' k₀ hbk₀), WithZero.exp_lt_exp]
      have e1 := hTv k hbk
      have e2 := hTv k₀ hbk₀
      have : g k * a < g k₀ * a := mul_lt_mul_of_pos_right hlt ha
      nlinarith
  rw [hzv, hxa, ← WithZero.exp_nsmul, ← WithZero.exp_log (hTv' k₀ hbk₀), WithZero.exp_le_exp,
    nsmul_eq_mul] at hval
  have e2 := hTv k₀ hbk₀
  have h1 : g k₀ * a ≤ (C.n * M : ℤ) * a := by nlinarith
  have h2 : g k₀ ≤ C.n * M := le_of_mul_le_mul_right h1 ha
  have h3 : g j ≤ g k₀ := hk₀ j hjJ
  simp only [hg] at h2 h3
  have : ((C.n * (b j).natDegree + (j : ℕ) * f.natDegree : ℕ) : ℤ) ≤ ((C.n * M : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

end Risch.G5
