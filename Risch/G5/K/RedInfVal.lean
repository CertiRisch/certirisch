import Risch.G5.K.LiftDiv
import Risch.G5.RedInfDeg

/-!
# K0-3 step 4: G5c milestone 2 (C2-br) over `K`: the infinite place (`gcd(n, deg f) = 1`)

`main`'s text over `K` (no map, except `ordK_bridge_infσ`: `toKK` → `toKKσ σ₀`, class σ (kind 1));
`main`'s `RedInfDeg` (`natDegree_nrmK_eq`, generic) is reused.

* `vInf_RK`: for `z = Σ bₖ yᵏ ≠ 0` and an infinite place `w`,
  `n·log v_w(z) = max_k (n·deg bₖ + k·deg f)·log v_w(x)` (the terms have distinct values;
  `inf_wdegK`'s argument).
* `log_vInf_xFK`: `log v_w(x) = n`. Every value `log v_w(z)` (`z = r/s`, `r, s ∈ R`) is a multiple of
  `log v_w(x)/n`, an integer since `n ∣ log v_w(x)` (`n·log v_w(y) = deg f·log v_w(x)`, `gcd = 1`);
  the valuation is normalized (a uniformizer has value `−1`), so the quotient is `1`.
* `infPlace_uniqueK`, `exists_infPlace'K`: there is exactly one infinite place.
* `ordK_bridge_infσ`: D-S2 at `∞`: `ordK(∞) = −deg N(b) = ord_w(z)` (`natDegree_nrmK_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- A coordinate of largest weight `n·deg bₖ + k·deg f`. -/
lemma exists_maxWtK {m d : ℕ} (b : Fin m → K[X]) (hb : b ≠ 0) :
    ∃ k₀, b k₀ ≠ 0 ∧ ∀ k, b k ≠ 0 → m * (b k).natDegree + (k : ℕ) * d ≤
      m * (b k₀).natDegree + (k₀ : ℕ) * d := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by by_contra h; push Not at h; exact hb (funext h)
  set J := Finset.univ.filter fun k => b k ≠ 0
  obtain ⟨k₀, hk₀J, hk₀⟩ := J.exists_max_image (fun k => m * (b k).natDegree + (k : ℕ) * d)
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  exact ⟨k₀, (Finset.mem_filter.1 hk₀J).2, fun k hk => hk₀ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)⟩

/-- **The value at an infinite place of `z ∈ R`.** -/
theorem vInf_RK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (w : Risch.GC.K.InfPlace C) (b : Fin C.n → Polynomial K) (z : FF C) (hz : InRK C z b) (k₀ : Fin C.n)
    (hk₀ : b k₀ ≠ 0) (hmax : ∀ k, b k ≠ 0 → C.n * (b k).natDegree + (k : ℕ) * f.natDegree ≤
      C.n * (b k₀).natDegree + (k₀ : ℕ) * f.natDegree) :
    vInf C w z ≠ 0 ∧ (C.n : ℤ) * WithZero.log (vInf C w z) =
      ((C.n * (b k₀).natDegree + (k₀ : ℕ) * f.natDegree : ℕ) : ℤ) * WithZero.log (vInf C w (xF C)) := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    rw [CPolynomial.natDegree_toPoly, h0, natDegree_zero] at hdf
    omega
  set a : ℤ := WithZero.log (vInf C w (xF C)) with hadef
  have hxa : vInf C w (xF C) = WithZero.exp a := (WithZero.exp_log (vInf_xF_ne_zeroK C w)).symm
  have ha : 0 < a := by
    have := one_lt_vInf_xFK C w
    rw [hxa, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    exact this
  have hpoly : ∀ g : K[X], g ≠ 0 → vInf C w (ιA g) = WithZero.exp ((g.natDegree : ℤ) * a) := by
    intro g hg
    rw [vInf_polyK C w g hg, hxa, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hy0 : vInf C w (yF C) ≠ 0 := by
    intro h0
    have := congrArg (vInf C w) (yF_pow_nK C hf)
    rw [map_pow, h0, zero_pow (by omega), hpoly _ hf0] at this
    exact WithZero.exp_ne_zero this.symm
  set c : ℤ := WithZero.log (vInf C w (yF C)) with hcdef
  have hyc : vInf C w (yF C) = WithZero.exp c := (WithZero.exp_log hy0).symm
  have hnc : (C.n : ℤ) * c = (f.natDegree : ℤ) * a := by
    have := congrArg (vInf C w) (yF_pow_nK C hf)
    rw [map_pow, hyc, hpoly _ hf0, ← WithZero.exp_nsmul, nsmul_eq_mul,
      ← CPolynomial.natDegree_toPoly] at this
    exact WithZero.exp_injective this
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
  have hginj : ∀ j k, g j = g k → j = k := by
    intro j k hjk
    simp only [hg] at hjk
    have hd : (C.n : ℤ) ∣ ((j : ℕ) - (k : ℕ) : ℤ) := by
      have h1 : (C.n : ℤ) ∣ (((j : ℕ) - (k : ℕ) : ℤ)) * f.natDegree :=
        ⟨(b k).natDegree - (b j).natDegree, by linear_combination hjk⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hgcd)).dvd_of_dvd_mul_right h1
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have hzv : vInf C w z = vInf C w (T k₀) := by
    rw [hzT, Valuation.map_sum_eq_of_lt _ (Finset.mem_univ k₀)]
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
    by_cases hbk : b k = 0
    · rw [hT0 k hbk, map_zero]
      exact zero_lt_iff.2 (hTv' k₀ hk₀)
    · have hle : g k ≤ g k₀ := by
        have := hmax k hbk; simp only [hg]; push_cast at this ⊢; exact_mod_cast this
      have hlt : g k < g k₀ := lt_of_le_of_ne hle (fun h => hk.2 (hginj _ _ h))
      rw [← WithZero.exp_log (hTv' k hbk), ← WithZero.exp_log (hTv' k₀ hk₀), WithZero.exp_lt_exp]
      have e1 := hTv k hbk
      have e2 := hTv k₀ hk₀
      have : g k * a < g k₀ * a := mul_lt_mul_of_pos_right hlt ha
      nlinarith
  refine ⟨by rw [hzv]; exact hTv' k₀ hk₀, ?_⟩
  rw [hzv, hTv k₀ hk₀, hg]
  push_cast; ring

/-- Every value at an infinite place is a multiple of `log v_w(x) / n` (`z = r/s`, `r, s ∈ R`). -/
lemma log_vInf_dvdK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (w : Risch.GC.K.InfPlace C)
    (m : ℤ) (hm : WithZero.log (vInf C w (xF C)) = C.n * m) (z : FF C) (hz : z ≠ 0) :
    m ∣ WithZero.log (vInf C w z) := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hR : ∀ r : Risch.GC.K.OC C, r ≠ 0 → vInf C w (r : FF C) ≠ 0 ∧ m ∣ WithZero.log (vInf C w (r : FF C)) := by
    intro r hr
    obtain ⟨b, hb⟩ := exists_inR_OCK C hf gw hgw r
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hr; apply Subtype.ext; rw [hb]; simp
    obtain ⟨k₀, hk₀, hmax⟩ := exists_maxWtK (d := f.natDegree) b hb0
    obtain ⟨h0, h1⟩ := vInf_RK C f hf hgcd w b _ hb k₀ hk₀ hmax
    refine ⟨h0, ⟨((C.n * (b k₀).natDegree + (k₀ : ℕ) * f.natDegree : ℕ) : ℤ), ?_⟩⟩
    rw [hm] at h1
    have hn0 : (C.n : ℤ) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
    exact mul_left_cancel₀ hn0 (by rw [h1]; ring)
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Risch.GC.K.OC C)) z
  simp only at hrs
  have hs : (s : Risch.GC.K.OC C) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hr : r ≠ 0 := by rintro rfl; rw [IsLocalization.mk'_zero] at hrs; exact hz hrs.symm
  have hmul : z * (s : Risch.GC.K.OC C) = (r : FF C) := by
    rw [← hrs]; exact IsLocalization.mk'_spec (FF C) r s
  obtain ⟨hr0, hr1⟩ := hR r hr
  obtain ⟨hs0, hs1⟩ := hR s hs
  have hz0 : vInf C w z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := congrArg (fun u => WithZero.log (vInf C w u)) hmul
  simp only [map_mul] at this
  rw [WithZero.log_mul hz0 hs0] at this
  have : WithZero.log (vInf C w z) = WithZero.log (vInf C w (r : FF C)) -
      WithZero.log (vInf C w ((s : Risch.GC.K.OC C) : FF C)) := by linarith
  rw [this]
  exact dvd_sub hr1 hs1

/-- **`log v_w(x) = n`** at every infinite place (`gcd(n, deg f) = 1`). -/
theorem log_vInf_xFK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (w : Risch.GC.K.InfPlace C) :
    WithZero.log (vInf C w (xF C)) = C.n := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  set a := WithZero.log (vInf C w (xF C))
  have ha : 0 < a := by
    have := one_lt_vInf_xFK C w
    rw [← WithZero.exp_log (vInf_xF_ne_zeroK C w), ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    exact this
  -- `n ∣ a`
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hf0 : CPolynomial.toPoly f ≠ 0 := by
    intro h0
    rw [CPolynomial.natDegree_toPoly, h0, natDegree_zero] at hdf
    omega
  have hy := vInf_RK C f hf hgcd w (fun k => if (k : ℕ) = 1 then 1 else 0) (yF C)
    (by
      unfold InRK
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro k _ hk
        have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h)
    ⟨1, by omega⟩ (by simp) (by
      intro k hk
      have : (k : ℕ) = 1 := by by_contra h; exact hk (by simp [h])
      simp [this])
  have hdvd : (C.n : ℤ) ∣ (f.natDegree : ℤ) * a := by
    refine ⟨WithZero.log (vInf C w (yF C)), ?_⟩
    have := hy.2
    simp only [if_true, natDegree_one, mul_zero, zero_add, one_mul] at this
    push_cast at this
    linarith
  have hna : (C.n : ℤ) ∣ a :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hgcd)).dvd_of_dvd_mul_left hdvd
  obtain ⟨m, hm⟩ := hna
  -- the uniformizer forces `m = 1`
  obtain ⟨ϖ, hϖ⟩ := w.1.valuation_exists_uniformizer (FF C.atInf)
  have h1 := log_vInf_dvdK C f hf hgcd gw hgw w m hm ((Risch.GC.K.phiInf C).symm ϖ) (by
    intro h0
    have := congrArg (Risch.GC.K.phiInf C) h0
    rw [RingEquiv.apply_symm_apply, map_zero] at this
    rw [this, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm)
  have hv : vInf C w ((Risch.GC.K.phiInf C).symm ϖ) = WithZero.exp (-1) := by
    rw [vInf, Valuation.comap_apply]
    show w.1.valuation (FF C.atInf) ((Risch.GC.K.phiInf C) ((Risch.GC.K.phiInf C).symm ϖ)) = _
    rw [RingEquiv.apply_symm_apply, hϖ]
  rw [hv, WithZero.log_exp] at h1
  have hm0 : 0 < m := by
    rcases lt_trichotomy m 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hm; omega
    · exact h
  have : m = 1 := Int.eq_one_of_dvd_one hm0.le (by rwa [Int.dvd_neg] at h1)
  rw [hm, this, mul_one]

/-- **At most one infinite place.** -/
theorem infPlace_uniqueK (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (w₁ w₂ : Risch.GC.K.InfPlace C) :
    w₁ = w₂ := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  -- the two valuations agree on `R`, hence on `FF C`
  have hR : ∀ r : Risch.GC.K.OC C, r ≠ 0 → vInf C w₁ (r : FF C) = vInf C w₂ (r : FF C) := by
    intro r hr
    obtain ⟨b, hb⟩ := exists_inR_OCK C hf gw hgw r
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hr; apply Subtype.ext; rw [hb]; simp
    obtain ⟨k₀, hk₀, hmax⟩ := exists_maxWtK (d := f.natDegree) b hb0
    obtain ⟨h0₁, h1₁⟩ := vInf_RK C f hf hgcd w₁ b _ hb k₀ hk₀ hmax
    obtain ⟨h0₂, h1₂⟩ := vInf_RK C f hf hgcd w₂ b _ hb k₀ hk₀ hmax
    rw [log_vInf_xFK C f hf hgcd gw hgw] at h1₁ h1₂
    have hn0 : (C.n : ℤ) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
    rw [← WithZero.exp_log h0₁, ← WithZero.exp_log h0₂]
    congr 1
    exact mul_left_cancel₀ hn0 (h1₁.trans h1₂.symm)
  have hall : ∀ z : FF C, vInf C w₁ z = vInf C w₂ z := by
    intro z
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Risch.GC.K.OC C)) z
    simp only at hrs
    rw [← hrs, IsLocalization.mk'_eq_mul_mk'_one, map_mul, map_mul]
    by_cases hr : r = 0
    · rw [hr, map_zero, map_zero, map_zero, zero_mul, zero_mul]
    have hs : (s : Risch.GC.K.OC C) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have h1 : IsLocalization.mk' (FF C) (1 : Risch.GC.K.OC C) s = ((s : Risch.GC.K.OC C) : FF C)⁻¹ := by
      rw [IsFractionRing.mk'_eq_div, map_one, one_div]; rfl
    rw [show (algebraMap (Risch.GC.K.OC C) (FF C) r) = (r : FF C) from rfl, hR r hr, h1, map_inv₀, map_inv₀,
      hR _ hs]
  have key : ∀ (w : Risch.GC.K.InfPlace C) (r : Risch.GC.K.OC C.atInf), r ∈ w.1.asIdeal ↔
      vInf C w ((Risch.GC.K.phiInf C).symm (r : FF C.atInf)) < 1 := fun w r => by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF C.atInf) w.1 r, vInf,
      Valuation.comap_apply]
    show _ ↔ w.1.valuation (FF C.atInf) ((Risch.GC.K.phiInf C) ((Risch.GC.K.phiInf C).symm _)) < 1
    rw [RingEquiv.apply_symm_apply]; rfl
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext r
  rw [key w₁, key w₂, hall]

/-- **An infinite place exists.** -/
theorem exists_infPlace'K : Nonempty (Risch.GC.K.InfPlace C) := by
  set P : Ideal K[X] := Ideal.span {X}
  have hP : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨Q, -, hQp, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (Risch.GC.K.OC C.atInf))
    (le_trans (Ideal.comap_bot_le_of_injective _ (Risch.GC.K.algebraMap_OC_injective C.atInf)) bot_le)
  have hX : algebraMap K[X] (Risch.GC.K.OC C.atInf) X ∈ Q := by
    rw [← Ideal.mem_comap, show Ideal.comap (algebraMap K[X] (Risch.GC.K.OC C.atInf)) Q = Ideal.under K[X] Q from rfl,
      hQP]
    exact Ideal.mem_span_singleton_self X
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hX
    exact X_ne_zero ((Risch.GC.K.algebraMap_OC_injective C.atInf) (hX.trans (map_zero _).symm))
  exact ⟨⟨⟨Q, hQp, hQ0⟩, hX⟩⟩

/-- **D-S2 at `∞`.** -/
theorem ordK_bridge_infσ {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (w : Risch.GC.K.InfPlace C)
    (z : FF C) (b : Fin C.n → Polynomial K) (hz : InRK C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKKσ σ₀ (CPolynomial.toPoly f)) (fun k => toKKσ σ₀ (b k)) none =
      ((-(WithZero.log (Risch.GC.K.Place.val C (.inr w) z)) : ℤ) : WithTop ℤ) := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hb0 : b ≠ 0 := by rintro rfl; apply hz0; rw [hz]; simp
  obtain ⟨k₀, hk₀, hmax⟩ := exists_maxWtK (d := f.natDegree) b hb0
  have hinj := (embσ σ₀).injective
  have hdeg : ∀ P : K[X], (toKKσ σ₀ P).natDegree = P.natDegree := fun P => by
    rw [toKKσ, natDegree_map_eq_of_injective hinj]
  have hne : ∀ P : K[X], toKKσ σ₀ P ≠ 0 ↔ P ≠ 0 := fun P =>
    (Polynomial.map_ne_zero_iff hinj)
  have hdf : (CPolynomial.toPoly f).natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  have hF0 : toKKσ σ₀ (CPolynomial.toPoly f) ≠ 0 := by
    rw [hne]; intro h0
    rw [h0, natDegree_zero] at hdf
    rw [← hdf, Nat.gcd_zero_right] at hgcd; omega
  obtain ⟨hN0, hNdeg⟩ := natDegree_nrmK_eq C.n (Nat.cast_ne_zero.2 (by omega)) _ hF0
    (by rw [hdeg, hdf]; exact hgcd) (fun k => toKKσ σ₀ (b k)) k₀ ((hne _).2 hk₀)
    (fun k hk => by rw [hdeg, hdeg, hdeg, hdf]; exact hmax k ((hne _).1 hk))
  obtain ⟨-, hv⟩ := vInf_RK C f hf hgcd w b z hz k₀ hk₀ hmax
  rw [log_vInf_xFK C f hf hgcd gw hgw] at hv
  have hn0 : (C.n : ℤ) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  have hlog : WithZero.log (vInf C w z) = ((C.n * (b k₀).natDegree + (k₀ : ℕ) * f.natDegree : ℕ) : ℤ) :=
    mul_left_cancel₀ hn0 (by rw [hv]; ring)
  rw [ordK, if_neg hN0, hNdeg, hdeg, hdeg, hdf, ← vInf_applyK, hlog]

end Risch.G5.K
