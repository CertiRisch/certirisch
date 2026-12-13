import Risch.Analytic.RealForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# ADR 0066, A6c-K: the generic crossing lemma (orders; no residue API)

If near `x` (punctured) `f = V′ + Σ cᵢ·logDeriv Uᵢ` with `f` analytic at `x` and every `Uᵢ`
meromorphic and not locally zero, then `V` has an analytic extension at `x` (K1) and
`Σ cᵢ·ord Uᵢ = 0` (K2).
-/

open Filter Topology

namespace Risch.Analytic.A6c

variable {x : ℂ}

/-- The integer order (`0` at `⊤`, never used there). -/
noncomputable def ordZ (u : ℂ → ℂ) (x : ℂ) : ℤ := (meromorphicOrderAt u x).untop₀

theorem ord_zero_fun : meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) x = ⊤ :=
  meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)

theorem ord_const_mul_ge (c : ℂ) (F : ℂ → ℂ) :
    meromorphicOrderAt F x ≤ meromorphicOrderAt (fun z => c * F z) x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    rw [ord_zero_fun]
    exact le_top
  · have h : (fun z => c * F z) = c • F := by
      ext z
      simp [smul_eq_mul]
    rw [h, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc]

theorem ord_sum_ge {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (m : WithTop ℤ)
    (h : ∀ i ∈ s, MeromorphicAt (F i) x ∧ m ≤ meromorphicOrderAt (F i) x) :
    MeromorphicAt (fun z => ∑ i ∈ s, F i z) x ∧
      m ≤ meromorphicOrderAt (fun z => ∑ i ∈ s, F i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MeromorphicAt.const 0 x, by rw [ord_zero_fun]; exact le_top⟩
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have heq : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      ext z
      simp [Finset.sum_insert ha]
    rw [heq]
    exact ⟨h1.1.add ih'.1, le_trans (le_min h1.2 ih'.2) (meromorphicOrderAt_add h1.1 ih'.1)⟩

theorem ord_logDeriv_ge {u : ℂ → ℂ} (hu : MeromorphicAt u x) (ht : meromorphicOrderAt u x ≠ ⊤) :
    -1 ≤ meromorphicOrderAt (logDeriv u) x := by
  by_cases h0 : meromorphicOrderAt u x = 0
  · refine le_trans ?_ (meromorphicOrderAt_logDeriv_nonneg hu h0)
    decide
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one hu h0 ht]

/-- The log part `Σ cᵢ·logDeriv Uᵢ` is meromorphic of order `≥ −1`. -/
theorem logPart_ge {ι : Type*} (s : Finset ι) (U : ι → ℂ → ℂ) (c : ι → ℂ)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) x ∧ meromorphicOrderAt (U i) x ≠ ⊤) :
    MeromorphicAt (fun z => ∑ i ∈ s, c i * logDeriv (U i) z) x ∧
      -1 ≤ meromorphicOrderAt (fun z => ∑ i ∈ s, c i * logDeriv (U i) z) x :=
  ord_sum_ge s (fun i z => c i * logDeriv (U i) z) (-1) fun i hi =>
    ⟨(MeromorphicAt.const (c i) x).mul (hU i hi).1.logDeriv,
      le_trans (ord_logDeriv_ge (hU i hi).1 (hU i hi).2) (ord_const_mul_ge (c i) _)⟩

/-- **A6c-K1.** `V` has an analytic extension at `x`. -/
theorem cross_v_nonneg {ι : Type*} (s : Finset ι) {f V : ℂ → ℂ} {U : ι → ℂ → ℂ} (c : ι → ℂ)
    (hf : AnalyticAt ℂ f x)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) x ∧ meromorphicOrderAt (U i) x ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] x] fun z => deriv V z + ∑ i ∈ s, c i * logDeriv (U i) z) :
    0 ≤ meromorphicOrderAt V x := by
  obtain ⟨hLm, hLo⟩ := logPart_ge s U c hU
  set L := fun z => ∑ i ∈ s, c i * logDeriv (U i) z with hLdef
  have hd : deriv V =ᶠ[𝓝[≠] x] f + (-L) := by
    filter_upwards [hid] with z hz
    simp only [Pi.add_apply, Pi.neg_apply, hz, hLdef]
    ring
  have hfm : MeromorphicAt f x := hf.meromorphicAt
  have hge : -1 ≤ meromorphicOrderAt (deriv V) x := by
    rw [meromorphicOrderAt_congr hd]
    refine le_trans ?_ (meromorphicOrderAt_add hfm hLm.neg)
    refine le_min (le_trans ?_ hf.meromorphicOrderAt_nonneg) ?_
    · decide
    · rw [← meromorphicOrderAt_neg]
      exact hLo
  by_contra hneg
  push Not at hneg
  cases hk : meromorphicOrderAt V x with
  | top => rw [hk] at hneg; exact absurd hneg (not_lt.2 le_top)
  | coe k =>
    rw [hk] at hneg
    have hk0 : k < 0 := by exact_mod_cast hneg
    have h1 : ((↑(k - 1 + 1) : ℂ)) ≠ 0 := by
      simp only [sub_add_cancel]
      exact_mod_cast hk0.ne
    have h2 : meromorphicOrderAt V x = ↑(k - 1 + 1) := by
      rw [hk]; simp
    have h3 := meromorphicOrderAt_deriv h1 h2
    rw [h3] at hge
    have : (-1 : ℤ) ≤ k - 1 := WithTop.coe_le_coe.1 hge
    omega

/-- The derivative of a germ of nonnegative order has nonnegative order. -/
theorem deriv_ord_nonneg {V : ℂ → ℂ} (hV : MeromorphicAt V x) (h : 0 ≤ meromorphicOrderAt V x) :
    MeromorphicAt (deriv V) x ∧ 0 ≤ meromorphicOrderAt (deriv V) x := by
  obtain ⟨g, hg, hVg⟩ := hV.meromorphicOrderAt_nonneg_iff.1 h
  have hd : deriv V =ᶠ[𝓝[≠] x] deriv g := hVg.nhdsNE_deriv
  refine ⟨hV.deriv, ?_⟩
  rw [meromorphicOrderAt_congr hd]
  exact hg.deriv.meromorphicOrderAt_nonneg

theorem subX_mero : MeromorphicAt (fun z => z - x) x :=
  (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun z => z - x) x).meromorphicAt

/-- The polar part of a log-derivative: `logDeriv u − m/(z − x)` has nonnegative order. -/
theorem logDeriv_sub_polar {u : ℂ → ℂ} (hu : MeromorphicAt u x)
    (ht : meromorphicOrderAt u x ≠ ⊤) :
    MeromorphicAt (fun z => logDeriv u z - (ordZ u x : ℂ) / (z - x)) x ∧
      0 ≤ meromorphicOrderAt (fun z => logDeriv u z - (ordZ u x : ℂ) / (z - x)) x := by
  have hm : meromorphicOrderAt u x = ((ordZ u x : ℤ) : WithTop ℤ) := by
    simp [ordZ, WithTop.coe_untop₀_of_ne_top ht]
  obtain ⟨h, hh, hh0, hu'⟩ := (meromorphicOrderAt_eq_int_iff hu).1 hm
  have hpol : MeromorphicAt (fun z => (ordZ u x : ℂ) / (z - x)) x :=
    (MeromorphicAt.const _ x).div subX_mero
  refine ⟨hu.logDeriv.sub hpol, ?_⟩
  -- near `x`, punctured: `h` analytic and nonzero
  have hnear : ∀ᶠ z in 𝓝[≠] x, AnalyticAt ℂ h z ∧ h z ≠ 0 :=
    nhdsWithin_le_nhds ((hh.eventually_analyticAt).and (hh.continuousAt.eventually_ne hh0))
  have hlog : logDeriv u =ᶠ[𝓝[≠] x] logDeriv (fun z => (z - x) ^ (ordZ u x) • h z) :=
    logDeriv_congr_nhdsNE hu'
  have heq : (fun z => logDeriv u z - (ordZ u x : ℂ) / (z - x)) =ᶠ[𝓝[≠] x] logDeriv h := by
    filter_upwards [hlog, hnear, self_mem_nhdsWithin] with z hz ⟨hza, hz0⟩ hzx
    have hzx' : z - x ≠ 0 := sub_ne_zero.2 hzx
    rw [hz]
    have hprod : (fun z => (z - x) ^ (ordZ u x) • h z) =
        (fun z => (z - x) ^ (ordZ u x)) * h := by
      ext w; simp [smul_eq_mul]
    have hd0 : DifferentiableAt ℂ (fun z => z - x) z := differentiableAt_id.sub_const x
    have hd1 : DifferentiableAt ℂ (fun z => (z - x) ^ ordZ u x) z := hd0.zpow (Or.inl hzx')
    rw [hprod, logDeriv_mul (f := fun z => (z - x) ^ ordZ u x) (g := h) z
      (zpow_ne_zero (ordZ u x) hzx') hz0 hd1 hza.differentiableAt,
      logDeriv_fun_zpow (f := fun z => z - x) hd0]
    have hl : logDeriv (fun z => z - x) z = 1 / (z - x) := by
      rw [logDeriv_apply]
      simp
    rw [hl]
    field_simp
    ring
  rw [meromorphicOrderAt_congr heq]
  exact (hh.eventually_analyticAt.self_of_nhds.deriv.div hh.eventually_analyticAt.self_of_nhds
    hh0).meromorphicOrderAt_nonneg

/-- `ρ/(z − x)` with `ρ ≠ 0` has order `−1`. -/
theorem ord_polar {ρ : ℂ} (hρ : ρ ≠ 0) :
    meromorphicOrderAt (fun z => ρ / (z - x)) x = -1 := by
  have h1 : (fun z => ρ / (z - x)) = (fun _ => ρ) / (fun z => z - x) := rfl
  rw [h1, meromorphicOrderAt_div (MeromorphicAt.const ρ x) subX_mero,
    meromorphicOrderAt_id_sub_const]
  classical
  rw [meromorphicOrderAt_const]
  simp only [hρ, ↓reduceIte]
  rfl

/-- **A6c-K (the generic crossing lemma).** -/
theorem cross_local {ι : Type*} (s : Finset ι) {f V : ℂ → ℂ} {U : ι → ℂ → ℂ} (c : ι → ℂ)
    (hf : AnalyticAt ℂ f x) (hV : MeromorphicAt V x)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) x ∧ meromorphicOrderAt (U i) x ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] x] fun z => deriv V z + ∑ i ∈ s, c i * logDeriv (U i) z) :
    0 ≤ meromorphicOrderAt V x ∧ ∑ i ∈ s, c i * (ordZ (U i) x : ℂ) = 0 := by
  have hV0 := cross_v_nonneg s c hf hU hid
  refine ⟨hV0, ?_⟩
  set ρ := ∑ i ∈ s, c i * (ordZ (U i) x : ℂ) with hρdef
  by_contra hρ
  obtain ⟨hdm, hdo⟩ := deriv_ord_nonneg hV hV0
  obtain ⟨hRm, hRo⟩ := ord_sum_ge s
    (fun i z => c i * (logDeriv (U i) z - (ordZ (U i) x : ℂ) / (z - x))) 0 fun i hi =>
      ⟨(MeromorphicAt.const (c i) x).mul (logDeriv_sub_polar (hU i hi).1 (hU i hi).2).1,
        le_trans (logDeriv_sub_polar (hU i hi).1 (hU i hi).2).2 (ord_const_mul_ge (c i) _)⟩
  set Rs := fun z => ∑ i ∈ s, c i * (logDeriv (U i) z - (ordZ (U i) x : ℂ) / (z - x))
  have heq : (fun z => ρ / (z - x)) =ᶠ[𝓝[≠] x] f + (-(deriv V) + -Rs) := by
    filter_upwards [hid, self_mem_nhdsWithin] with z hz hzx
    have hzx' : z - x ≠ 0 := sub_ne_zero.2 hzx
    have hRs : Rs z = (∑ i ∈ s, c i * logDeriv (U i) z) - ρ * (z - x)⁻¹ := by
      simp only [Rs, hρdef, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.add_apply, Pi.neg_apply, hz, hRs]
    ring
  have hge : 0 ≤ meromorphicOrderAt (fun z => ρ / (z - x)) x := by
    rw [meromorphicOrderAt_congr heq]
    refine le_trans (le_min hf.meromorphicOrderAt_nonneg ?_)
      (meromorphicOrderAt_add hf.meromorphicAt (hdm.neg.add hRm.neg))
    refine le_trans (le_min ?_ ?_) (meromorphicOrderAt_add hdm.neg hRm.neg)
    · rw [← meromorphicOrderAt_neg]; exact hdo
    · rw [← meromorphicOrderAt_neg]; exact hRo
  rw [ord_polar hρ] at hge
  exact absurd hge (by decide)


/-! ## A6c-K′: the real corollary, one slot at a time -/

open Risch.Analytic.A6b in
/-- A meromorphic `U` of finite order `m` at `x` is `(z − x)^m·exp L` near `x`, `L` analytic. -/
theorem slot_factor {U : ℂ → ℂ} (hU : MeromorphicAt U x) (ht : meromorphicOrderAt U x ≠ ⊤) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L x ∧
      ∀ᶠ z in 𝓝[≠] x, U z = (z - x) ^ (ordZ U x) * Complex.exp (L z) := by
  have hm : meromorphicOrderAt U x = ((ordZ U x : ℤ) : WithTop ℤ) := by
    simp [ordZ, WithTop.coe_untop₀_of_ne_top ht]
  obtain ⟨h, hh, hh0, hU'⟩ := (meromorphicOrderAt_eq_int_iff hU).1 hm
  obtain ⟨L, hL, hexp⟩ := local_log hh hh0
  refine ⟨L, hL, ?_⟩
  filter_upwards [hU', nhdsWithin_le_nhds hexp] with z hz hz'
  rw [hz, hz', smul_eq_mul]

/-- Pull a punctured complex neighbourhood statement back to the punctured real line. -/
theorem ev_real_punct {t₀ : ℝ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (t₀ : ℂ), P z) :
    ∀ᶠ t : ℝ in 𝓝[≠] t₀, P t := by
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.tendsto t₀ |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa [Complex.ofReal_inj] using ht)
  exact hc.eventually h

theorem norm_sub_zpow (t t₀ : ℝ) (m : ℤ) :
    ‖((t : ℂ) - t₀) ^ m‖ = |t - t₀| ^ m := by
  rw [norm_zpow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The `log‖·‖` term splits: `log‖U t‖ = m·log|t − t₀| + Re L(t)`. -/
theorem slot_log {t₀ : ℝ} {U L : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] (t₀ : ℂ), U z = (z - t₀) ^ (ordZ U t₀) * Complex.exp (L z)) :
    ∀ᶠ t : ℝ in 𝓝[≠] t₀,
      Real.log ‖U t‖ = (ordZ U t₀ : ℝ) * Real.log |t - t₀| + (L t).re := by
  filter_upwards [ev_real_punct hf, self_mem_nhdsWithin] with t ht htne
  have h0 : |t - t₀| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 htne)
  rw [ht, norm_mul, norm_sub_zpow, Complex.norm_exp,
    Real.log_mul (zpow_ne_zero _ h0) (Real.exp_pos _).ne', Real.log_zpow, Real.log_exp]

/-- A continuous function with values in `2πℤ` on `(a, b)` is constant. -/
theorem two_pi_const_Ioo {a b : ℝ} {d : ℝ → ℝ} (hd : ContinuousOn d (Set.Ioo a b))
    (h : ∀ t ∈ Set.Ioo a b, ∃ n : ℤ, d t = n * (2 * Real.pi)) {t t' : ℝ}
    (ht : t ∈ Set.Ioo a b) (ht' : t' ∈ Set.Ioo a b) : d t = d t' := by
  have : PreconnectedSpace (Set.Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  let f : Set.Ioo a b → ℝ := fun p => d p
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have hdp : ContinuousAt d p := hd.continuousAt (isOpen_Ioo.mem_nhds p.2)
    have hev := Risch.Analytic.A6b.eventually_eq_of_two_pi hdp
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds p.2) fun s hs => h s hs)
    exact continuous_subtype_val.continuousAt.eventually hev
  exact hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t', ht'⟩

/-- On a side interval `(a, b)` of `t₀` where `U t = r(t)·exp L(t)` with `r(t) = σ·|r(t)|`,
`σ = exp(iφ)` fixed, a continuous argument is `Im L + φ + 2πk` for one `k`. -/
theorem slot_arg_side {a b φ : ℝ} {W : ℝ → ℂ} {L : ℂ → ℂ} {θ : ℝ → ℝ} {r : ℝ → ℝ}
    (hL : ContinuousOn (fun t : ℝ => (L t).im) (Set.Ioo a b))
    (hθ : Risch.Analytic.A6b.ContArg (Set.Ioo a b) W θ)
    (hU : ∀ t ∈ Set.Ioo a b, W t = ((|r t| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * Complex.exp (L t))
    (hr : ∀ t ∈ Set.Ioo a b, r t ≠ 0) :
    ∃ k : ℤ, ∀ t ∈ Set.Ioo a b, θ t = (L t).im + φ + k * (2 * Real.pi) := by
  have hint : ∀ t ∈ Set.Ioo a b, ∃ n : ℤ, θ t - (L t).im - φ = n * (2 * Real.pi) := by
    intro t ht
    have h1 : W t = (‖W t‖ : ℂ) * Complex.exp (θ t * Complex.I) := hθ.2 t ht
    rw [hU t ht] at h1
    have hn0 : ((|r t| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * Complex.exp (L t) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
      exact_mod_cast abs_ne_zero.2 (hr t ht)
    have hnorm : ‖((|r t| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * Complex.exp (L t)‖ =
        |r t| * Real.exp (L t).re := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp, mul_one]
    rw [hnorm] at h1
    -- `exp(iθ) = exp(i(φ + Im L))`
    have hL' : Complex.exp (L t) = (Real.exp (L t).re : ℂ) * Complex.exp ((L t).im * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im (L t)]
      rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hL'] at h1
    have hpos : ((|r t| * Real.exp (L t).re : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (abs_ne_zero.2 (hr t ht)) (Real.exp_pos _).ne'
    have h2 : Complex.exp (θ t * Complex.I) = Complex.exp ((φ + (L t).im : ℝ) * Complex.I) := by
      have h3 : ((|r t| * Real.exp (L t).re : ℝ) : ℂ) * Complex.exp (θ t * Complex.I) =
          ((|r t| * Real.exp (L t).re : ℝ) : ℂ) * Complex.exp ((φ + (L t).im : ℝ) * Complex.I) := by
        rw [← h1]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      exact mul_left_cancel₀ hpos h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_zero, mul_one, zero_add, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at this
    linarith
  by_cases hne : (Set.Ioo a b).Nonempty
  · obtain ⟨t₁, ht₁⟩ := hne
    obtain ⟨k, hk⟩ := hint t₁ ht₁
    refine ⟨k, fun t ht => ?_⟩
    have hc : ContinuousOn (fun t => θ t - (L t).im - φ) (Set.Ioo a b) :=
      (hθ.1.sub hL).sub continuousOn_const
    have := two_pi_const_Ioo hc hint ht ht₁
    linarith
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hne⟩


/-- The sign factor on each side: `((t : ℂ) − t₀)^m = |(t − t₀)^m|·exp(iφ)` with `φ = 0` on the
right and `φ = mπ` on the left. -/
theorem side_factor_right {t t₀ : ℝ} (h : t₀ < t) (m : ℤ) :
    ((t : ℂ) - t₀) ^ m = ((|(t - t₀) ^ m| : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) := by
  rw [abs_of_pos (zpow_pos (sub_pos.2 h) m)]
  push_cast
  simp

theorem side_factor_left {t t₀ : ℝ} (h : t < t₀) (m : ℤ) :
    ((t : ℂ) - t₀) ^ m = ((|(t - t₀) ^ m| : ℝ) : ℂ) * Complex.exp (((m : ℝ) * Real.pi : ℝ) * Complex.I) := by
  have hneg : ((t : ℂ) - t₀) = (-1) * ((|t - t₀| : ℝ) : ℂ) := by
    rw [abs_of_neg (sub_neg.2 h)]
    push_cast
    ring
  have he : Complex.exp (((m : ℝ) * Real.pi : ℝ) * Complex.I) = (-1) ^ m := by
    push_cast
    rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hneg, mul_zpow, he, abs_zpow]
  push_cast
  ring

/-- **A6c-K′ (the real corollary).** Near an excluded point `t₀` where the integrand is analytic,
the real form `R = Re V + Σ (Re cᵢ·log‖Uᵢ‖ − Im cᵢ·θᵢ)`, with continuous arguments chosen on
each side separately, has one-sided limits, and they differ by `−2π·Σ kᵢ·Im cᵢ`, `kᵢ ∈ ℤ`. -/
theorem cross_real {ι : Type*} (s : Finset ι) {t₀ : ℝ} {f Vc : ℂ → ℂ} {U : ι → ℂ → ℂ}
    (c : ι → ℂ) (hf : AnalyticAt ℂ f t₀) (hV : MeromorphicAt Vc t₀)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) t₀ ∧ meromorphicOrderAt (U i) t₀ ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] (t₀ : ℂ)] fun z => deriv Vc z + ∑ i ∈ s, c i * logDeriv (U i) z)
    (V : ℝ → ℂ) (hVr : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = Vc t)
    (Ur : ι → ℝ → ℂ) (hUr : ∀ i ∈ s, ∀ᶠ t : ℝ in 𝓝[≠] t₀, Ur i t = U i t)
    (θ : ι → ℝ → ℝ) {a b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hθl : ∀ i ∈ s, (c i).im ≠ 0 → Risch.Analytic.A6b.ContArg (Set.Ioo a t₀) (Ur i) (θ i))
    (hθr : ∀ i ∈ s, (c i).im ≠ 0 → Risch.Analytic.A6b.ContArg (Set.Ioo t₀ b) (Ur i) (θ i)) :
    let R := fun t : ℝ => (V t).re + ∑ i ∈ s, ((c i).re * Real.log ‖Ur i t‖ - (c i).im * θ i t)
    ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] t₀) (𝓝 Lm) ∧ Tendsto R (𝓝[>] t₀) (𝓝 Lp) ∧
      ∃ k : ι → ℤ, Lp - Lm = -(2 * Real.pi) * ∑ i ∈ s, (k i : ℝ) * (c i).im := by
  intro R
  classical
  obtain ⟨hV0, hρ⟩ := cross_local s c hf hV hU hid
  obtain ⟨g, hg, hVg⟩ := hV.meromorphicOrderAt_nonneg_iff.1 hV0
  choose! L hL hfac using fun i hi => slot_factor (hU i hi).1 (hU i hi).2
  set m : ι → ℤ := fun i => ordZ (U i) t₀ with hm
  -- `Σ Re cᵢ·mᵢ = 0` and `Σ Im cᵢ·mᵢ = 0`
  have hre : ∑ i ∈ s, (c i).re * (m i : ℝ) = 0 := by
    have := congrArg Complex.re hρ
    simpa [Complex.re_sum, Complex.mul_re, hm] using this
  have him : ∑ i ∈ s, (c i).im * (m i : ℝ) = 0 := by
    have := congrArg Complex.im hρ
    simpa [Complex.im_sum, Complex.mul_im, hm] using this
  -- one punctured real neighbourhood where everything holds
  have hall : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = g t ∧ ∀ i ∈ s, Ur i t = U i t ∧
      U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧
      Real.log ‖U i t‖ = (m i : ℝ) * Real.log |t - t₀| + (L i t).re ∧
      AnalyticAt ℂ (L i) t := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = g t := by
      filter_upwards [hVr, ev_real_punct hVg] with t h1 h2 using h1.trans h2
    have h2 : ∀ᶠ t : ℝ in 𝓝[≠] t₀, ∀ i ∈ s, Ur i t = U i t ∧
        U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧
        Real.log ‖U i t‖ = (m i : ℝ) * Real.log |t - t₀| + (L i t).re ∧
        AnalyticAt ℂ (L i) t :=
      (Filter.eventually_all_finset s).2 fun i hi => by
        filter_upwards [hUr i hi, ev_real_punct (hfac i hi), slot_log (hfac i hi),
          nhdsWithin_le_nhds (Risch.Analytic.A6b.ev_real (hL i hi).eventually_analyticAt)]
          with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    exact h1.and h2
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hall)
  set δ' := min δ (min (t₀ - a) (b - t₀)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (lt_min (by linarith) (by linarith))
  have hP : ∀ t : ℝ, t ≠ t₀ → |t - t₀| < δ' → V t = g t ∧ ∀ i ∈ s, Ur i t = U i t ∧
      U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧
      Real.log ‖U i t‖ = (m i : ℝ) * Real.log |t - t₀| + (L i t).re ∧
      AnalyticAt ℂ (L i) t := fun t ht hd =>
    hδP (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_left _ _)) ht
  set Ir := Set.Ioo t₀ (t₀ + δ')
  set Il := Set.Ioo (t₀ - δ') t₀
  have hIr : ∀ t ∈ Ir, t ≠ t₀ ∧ |t - t₀| < δ' := fun t ht =>
    ⟨ht.1.ne', by rw [abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2]⟩
  have hIl : ∀ t ∈ Il, t ≠ t₀ ∧ |t - t₀| < δ' := fun t ht =>
    ⟨ht.2.ne, by rw [abs_of_neg (sub_neg.2 ht.2)]; linarith [ht.1]⟩
  have hIrb : Ir ⊆ Set.Ioo t₀ b := fun t ht =>
    ⟨ht.1, by linarith [ht.2, min_le_right δ (min (t₀ - a) (b - t₀)),
      min_le_right (t₀ - a) (b - t₀)]⟩
  have hIla : Il ⊆ Set.Ioo a t₀ := fun t ht =>
    ⟨by linarith [ht.1, min_le_right δ (min (t₀ - a) (b - t₀)),
      min_le_left (t₀ - a) (b - t₀)], ht.2⟩
  have hImc : ∀ i ∈ s, ∀ I ⊆ Set.Ioo (t₀ - δ') (t₀ + δ'), (∀ t ∈ I, t ≠ t₀) →
      ContinuousOn (fun t : ℝ => (L i t).im) I := by
    intro i hi I hI hne t ht
    have h1 : |t - t₀| < δ' := by
      have := hI ht; rw [abs_lt]; constructor <;> linarith [this.1, this.2]
    have ha := ((hP t (hne t ht) h1).2 i hi).2.2.2
    exact (Complex.continuous_im.continuousAt.comp
      (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have contArg_mono : ∀ {I I' : Set ℝ} {W : ℝ → ℂ} {θ' : ℝ → ℝ}, I ⊆ I' →
      Risch.Analytic.A6b.ContArg I' W θ' → Risch.Analytic.A6b.ContArg I W θ' :=
    fun hII h => ⟨h.1.mono hII, fun t ht => h.2 t (hII ht)⟩
  -- the continuous part `C`
  set C : ℝ → ℝ := fun t => (g t).re + ∑ i ∈ s, ((c i).re * (L i t).re - (c i).im * (L i t).im)
    with hCdef
  have hLc : ∀ i ∈ s, ContinuousAt (fun t : ℝ => L i t) t₀ := fun i hi =>
    (hL i hi).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hCc : ContinuousAt C t₀ := by
    refine (Complex.continuous_re.continuousAt.comp
      (hg.continuousAt.comp Complex.continuous_ofReal.continuousAt)).add ?_
    exact tendsto_finsetSum s fun i hi =>
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (hLc i hi))).sub
        (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (hLc i hi)))
  -- the side integers
  have hkr : ∀ i ∈ s, ∃ k : ℤ, ∀ t ∈ Ir,
      (c i).im * θ i t = (c i).im * ((L i t).im + k * (2 * Real.pi)) := by
    intro i hi
    by_cases hc : (c i).im = 0
    · exact ⟨0, fun t _ => by rw [hc, zero_mul, zero_mul]⟩
    obtain ⟨k, hk⟩ := slot_arg_side (φ := 0) (r := fun t => (t - t₀) ^ (m i))
      (hImc i hi Ir (fun t ht => by obtain ⟨h1, h2⟩ := (show t₀ < t ∧ t < t₀ + δ' from ht); exact ⟨by linarith, h2⟩)
        fun t ht => (hIr t ht).1)
      (contArg_mono hIrb (hθr i hi hc))
      (fun t ht => by
        obtain ⟨-, h2⟩ := hP t (hIr t ht).1 (hIr t ht).2
        obtain ⟨e1, e2, -, -⟩ := h2 i hi
        rw [e1, e2, side_factor_right ht.1])
      (fun t ht => zpow_ne_zero _ (sub_ne_zero.2 (hIr t ht).1))
    exact ⟨k, fun t ht => by rw [hk t ht]; ring⟩
  have hkl : ∀ i ∈ s, ∃ k : ℤ, ∀ t ∈ Il,
      (c i).im * θ i t = (c i).im * ((L i t).im + (m i : ℝ) * Real.pi + k * (2 * Real.pi)) := by
    intro i hi
    by_cases hc : (c i).im = 0
    · exact ⟨0, fun t _ => by rw [hc, zero_mul, zero_mul]⟩
    obtain ⟨k, hk⟩ := slot_arg_side (φ := (m i : ℝ) * Real.pi) (r := fun t => (t - t₀) ^ (m i))
      (hImc i hi Il (fun t ht => by obtain ⟨h1, h2⟩ := (show t₀ - δ' < t ∧ t < t₀ from ht); exact ⟨h1, by linarith⟩) fun t ht => (hIl t ht).1)
      (contArg_mono hIla (hθl i hi hc))
      (fun t ht => by
        obtain ⟨-, h2⟩ := hP t (hIl t ht).1 (hIl t ht).2
        obtain ⟨e1, e2, -, -⟩ := h2 i hi
        rw [e1, e2, side_factor_left ht.2])
      (fun t ht => zpow_ne_zero _ (sub_ne_zero.2 (hIl t ht).1))
    exact ⟨k, fun t ht => by rw [hk t ht]⟩
  choose! kp hkp using hkr
  choose! km hkm using hkl
  -- `R` on each side
  have hRr : ∀ t ∈ Ir, R t = C t - (2 * Real.pi) * ∑ i ∈ s, (c i).im * (kp i : ℝ) := by
    intro t ht
    obtain ⟨hv, h2⟩ := hP t (hIr t ht).1 (hIr t ht).2
    have hterm : ∀ i ∈ s, (c i).re * Real.log ‖Ur i t‖ - (c i).im * θ i t =
        ((c i).re * (L i t).re - (c i).im * (L i t).im) + (c i).re * (m i : ℝ) * Real.log |t - t₀|
          - (2 * Real.pi) * ((c i).im * (kp i : ℝ)) := by
      intro i hi
      obtain ⟨e1, -, e3, -⟩ := h2 i hi
      rw [e1, e3, hkp i hi t ht]
      ring
    simp only [R, hCdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hre, hv]
    ring
  have hRl : ∀ t ∈ Il, R t = C t - (2 * Real.pi) * ∑ i ∈ s, (c i).im * (km i : ℝ) := by
    intro t ht
    obtain ⟨hv, h2⟩ := hP t (hIl t ht).1 (hIl t ht).2
    have hterm : ∀ i ∈ s, (c i).re * Real.log ‖Ur i t‖ - (c i).im * θ i t =
        ((c i).re * (L i t).re - (c i).im * (L i t).im) + (c i).re * (m i : ℝ) * Real.log |t - t₀|
          - Real.pi * ((c i).im * (m i : ℝ)) - (2 * Real.pi) * ((c i).im * (km i : ℝ)) := by
      intro i hi
      obtain ⟨e1, -, e3, -⟩ := h2 i hi
      rw [e1, e3, hkm i hi t ht]
      ring
    simp only [R, hCdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hre, him, hv]
    ring
  have hCt : Tendsto C (𝓝 t₀) (𝓝 (C t₀)) := hCc.tendsto
  refine ⟨C t₀ - (2 * Real.pi) * ∑ i ∈ s, (c i).im * (km i : ℝ),
    C t₀ - (2 * Real.pi) * ∑ i ∈ s, (c i).im * (kp i : ℝ), ?_, ?_, fun i => kp i - km i, ?_⟩
  · refine ((hCt.mono_left nhdsWithin_le_nhds).sub_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show t₀ - δ' < t₀ by linarith)] with t ht
    exact (hRl t ht).symm
  · refine ((hCt.mono_left nhdsWithin_le_nhds).sub_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + δ' by linarith)] with t ht
    exact (hRr t ht).symm
  · have : ∑ i ∈ s, ((kp i - km i : ℤ) : ℝ) * (c i).im =
        ∑ i ∈ s, (c i).im * (kp i : ℝ) - ∑ i ∈ s, (c i).im * (km i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [this]
    ring


/-! ## A6c-G: global assembly on an interval -/

/-- A function with derivative `0` on an open set is locally constant there. -/
theorem const_near {G : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hG : ∀ y ∈ S, HasDerivAt G 0 y)
    {t : ℝ} (ht : t ∈ S) : ∀ᶠ y in 𝓝 t, G y = G t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS t ht
  filter_upwards [Metric.ball_mem_nhds t hε] with y hy
  exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball t ε).isPreconnected
    (fun w hw => (hG w (hball hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hG w (hball hw)).deriv) hy (Metric.mem_ball_self hε)

/-- Constancy on a side interval with derivative `0`. -/
theorem const_Ioo {G : ℝ → ℝ} {a b : ℝ} (hG : ∀ y ∈ Set.Ioo a b, HasDerivAt G 0 y) {y w : ℝ}
    (hy : y ∈ Set.Ioo a b) (hw : w ∈ Set.Ioo a b) : G y = G w :=
  IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun u hu => (hG u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hG u hu).deriv) hy hw

/-- **A6c-G (global assembly).** On an open preconnected `J` where `f` is continuous, if `R` is
an antiderivative of `f` off a set `Z` that is discrete in `J` (every point of `J` has a
punctured neighbourhood free of `Z`), and at every `z ∈ Z` the one-sided limits of `R` exist and
differ by an element of the subgroup `Λ`, then `f` has an antiderivative `F` on all of `J`, and
`F − R` takes values in one coset of `Λ` on `J \ Z`. -/
theorem cross_global {J Z : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f R : ℝ → ℝ}
    (hf : ContinuousOn f J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (hR : ∀ t ∈ J \ Z, HasDerivAt R (f t) t) (Λ : AddSubgroup ℝ)
    (hjump : ∀ z ∈ Z, ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧ Tendsto R (𝓝[>] z) (𝓝 Lp) ∧
      Lp - Lm ∈ Λ) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (f t) t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - R t₂) - (F t₁ - R t₁) ∈ Λ := by
  classical
  rcases J.eq_empty_or_nonempty with hJe | ⟨b₀, hb₀⟩
  · exact ⟨0, fun t ht => by simp [hJe] at ht, fun t ht => by simp [hJe] at ht⟩
  -- the antiderivative, by the FTC
  have hoc : J.OrdConnected := hJc.ordConnected
  set F : ℝ → ℝ := fun u => ∫ x in b₀..u, f x with hF
  have hFd : ∀ t ∈ J, HasDerivAt F (f t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hoc.uIcc_subset hb₀ ht)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter hJo t ht) (hf.continuousAt (hJo.mem_nhds ht))
  refine ⟨F, hFd, ?_⟩
  set G : ℝ → ℝ := fun t => F t - R t with hG
  have hG0 : ∀ t ∈ J \ Z, HasDerivAt G 0 t := fun t ht => by
    have := (hFd t ht.1).sub (hR t ht)
    rwa [sub_self] at this
  have hJZo : IsOpen (J \ Z) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h1 : ∀ᶠ y in 𝓝 t, y ∉ Z := by
      filter_upwards [eventually_nhdsWithin_iff.1 (hZd t ht.1)] with y hy
      by_cases hyt : y = t
      · rw [hyt]; exact ht.2
      · exact hy hyt
    filter_upwards [h1, hJo.mem_nhds ht.1] with y h1 h2 using ⟨h2, h1⟩
  choose! Lm Lp hLm hLp hΛ using hjump
  -- the class of `G`, by the right limit at `Z`
  let p : J → ℝ ⧸ Λ := fun t => if (t : ℝ) ∈ Z then
    ((F t - Lp t : ℝ) : ℝ ⧸ Λ) else ((G t : ℝ) : ℝ ⧸ Λ)
  have hlc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t, htJ⟩
    suffices hs : ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ J, p ⟨y, hy⟩ = p ⟨t, htJ⟩ from
      (continuous_subtype_val.continuousAt.eventually hs).mono fun y hy => hy y.2
    by_cases htZ : t ∈ Z
    · -- an isolated point of `Z`: `G` constant on each side
      obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
        ((eventually_nhdsWithin_iff.1 (hZd t htJ)).and (hJo.mem_nhds htJ))
      have hside : ∀ y, y ≠ t → dist y t < ε → y ∈ J \ Z := fun y hyt hd =>
        ⟨(hεP hd).2, (hεP hd).1 hyt⟩
      have hl : ∀ y ∈ Set.Ioo (t - ε) t, HasDerivAt G 0 y := fun y hy =>
        hG0 y (hside y hy.2.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      have hr : ∀ y ∈ Set.Ioo t (t + ε), HasDerivAt G 0 y := fun y hy =>
        hG0 y (hside y hy.1.ne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      have hFc : ContinuousAt F t := (hFd t htJ).continuousAt
      -- left value
      have hGl : ∀ y ∈ Set.Ioo (t - ε) t, G y = F t - Lm t := by
        intro y hy
        have h1 : Tendsto G (𝓝[<] t) (𝓝 (F t - Lm t)) :=
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLm t htZ)
        have h2 : Tendsto G (𝓝[<] t) (𝓝 (G y)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show t - ε < t by linarith)] with w hw
          exact const_Ioo hl hy hw
        exact tendsto_nhds_unique h2 h1
      have hGr : ∀ y ∈ Set.Ioo t (t + ε), G y = F t - Lp t := by
        intro y hy
        have h1 : Tendsto G (𝓝[>] t) (𝓝 (F t - Lp t)) :=
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLp t htZ)
        have h2 : Tendsto G (𝓝[>] t) (𝓝 (G y)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with w hw
          exact const_Ioo hr hy hw
        exact tendsto_nhds_unique h2 h1
      filter_upwards [Metric.ball_mem_nhds t hε] with y hy hyJ
      have hd : dist y t < ε := hy
      simp only [p, htZ, ↓reduceIte]
      rcases lt_trichotomy y t with hlt | heq | hgt
      · have hyZ := (hside y hlt.ne hd).2
        have hyI : y ∈ Set.Ioo (t - ε) t := ⟨by rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1], hlt⟩
        simp only [hyZ, ↓reduceIte, hGl y hyI]
        rw [QuotientAddGroup.eq]
        have := Λ.neg_mem (hΛ t htZ)
        convert this using 1
        ring
      · subst heq; simp [htZ]
      · have hyZ := (hside y hgt.ne' hd).2
        have hyI : y ∈ Set.Ioo t (t + ε) := ⟨hgt, by rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]⟩
        simp only [hyZ, ↓reduceIte, hGr y hyI]
    · filter_upwards [const_near hJZo hG0 ⟨htJ, htZ⟩, hJZo.mem_nhds ⟨htJ, htZ⟩] with y hy hyZ hyJ
      simp only [p, htZ, hyZ.2, ↓reduceIte, hy]
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJc
  intro t₁ ht₁ t₂ ht₂
  have h := hlc.apply_eq_of_preconnectedSpace ⟨t₁, ht₁.1⟩ ⟨t₂, ht₂.1⟩
  simp only [p, ht₁.2, ht₂.2, ↓reduceIte] at h
  have := QuotientAddGroup.eq.1 h
  convert this using 1
  simp only [hG]
  ring


/-- **A6c-G∃ (re-choosing the arguments).** In the setting of `cross_global` with
`Λ = {−2π·Σ kᵢ·Im cᵢ}`: integer functions `n`, locally constant on `J \ Z`, with
`F − C = R − 2π·Σ nᵢ·Im cᵢ` on `J \ Z`. With `R = B − Σ Im cᵢ·θᵢ`, the arguments
`θᵢ + 2π·nᵢ` (continuous on `J \ Z`) make the real form equal to `F − C`. -/
theorem cross_exists_shift {ι : Type*} (s : Finset ι) (c : ι → ℂ) {J Z : Set ℝ} {F R : ℝ → ℝ}
    (hFR : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - R y = F t - R t)
    (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ k : ι → ℤ,
      (F t₂ - R t₂) - (F t₁ - R t₁) = -(2 * Real.pi) * ∑ i ∈ s, (k i : ℝ) * (c i).im) :
    ∃ (n : ℝ → ι → ℤ) (C : ℝ), (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, n y = n t) ∧
      ∀ t ∈ J \ Z, F t - C = R t - 2 * Real.pi * ∑ i ∈ s, (n t i : ℝ) * (c i).im := by
  classical
  rcases (J \ Z).eq_empty_or_nonempty with he | ⟨t₁, ht₁⟩
  · exact ⟨fun _ _ => 0, 0, fun t ht => by simp [he] at ht, fun t ht => by simp [he] at ht⟩
  -- the integers as a function of the value of `F − R`
  let κ : ℝ → ι → ℤ := fun y =>
    if h : ∃ k : ι → ℤ, y = -(2 * Real.pi) * ∑ i ∈ s, (k i : ℝ) * (c i).im then h.choose else 0
  refine ⟨fun t => κ ((F t - R t) - (F t₁ - R t₁)), F t₁ - R t₁, fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [hFR t ht] with y hy
    rw [hy]
  · have hex := hΛ t₁ ht₁ t ht
    have hk : (F t - R t) - (F t₁ - R t₁) =
        -(2 * Real.pi) * ∑ i ∈ s, (κ ((F t - R t) - (F t₁ - R t₁)) i : ℝ) * (c i).im := by
      simp only [κ, hex, ↓reduceDIte]
      exact hex.choose_spec
    linarith

end Risch.Analytic.A6c
