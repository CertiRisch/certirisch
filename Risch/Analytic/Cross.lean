import Risch.Analytic.RealForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# ADR 0066, stage A6c: crossing excluded points on real intervals

Signed off by the lead (2026-12-13) as draft v2, with the changes of ADR 0066 §14 (the shared jump
lattice `jumpLattice` and exactness `jump_exact`, the maps as hypotheses of the unconditional
corollary, the read-off definite integral). Built as A6c-b.

- **A6c-K** (`cross_local`): near a point where `f = V′ + Σ cᵢ·logDeriv Uᵢ` with `f` analytic, `V` has
  an analytic extension and `Σ cᵢ·ord Uᵢ = 0` (orders only, no residues).
- **A6c-K′** (`cross_real`): the real form has one-sided limits there, differing by `−2π·Σ kᵢ·Im cᵢ`.
- **A6c-G** (`cross_global`): global assembly on an interval (the class of `F − R` modulo `Λ` is
  locally constant).
- **A6c-C** (`integrand_continuousOn`): ADR 0026's conditions imply continuity.
- **A6c-S/R ∀ and ∃** (`realForm_cross_struct`, `realForm_cross`, `realForm_cross_exists_struct`,
  `realForm_cross_exists`): `integrateExpr`'s real form, read with suitable continuous arguments, is
  one antiderivative on the whole interval; with any arguments, the jumps lie in `jumpLattice c`.
- **D-Λ** (`jumpLattice`) and **A6c-X** (`jump_exact`): the lattice, and every element reached by
  shifting the arguments on one side of a point of `Z`.
- **D-Z** (`exclSet`), **A6c-E/E1/U** (`cross_reps_exist`, `exclSet_discrete`,
  `realForm_cross_unconditional`): the hypotheses can be met for the run's own answers.
- **A6c-Uq, A6c-DI, A6c-DIR** (`antideriv_unique`, `cross_integral`, `realForm_cross_integral`).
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
an antiderivative of `f` off a set `Z` that is closed and discrete in `J` (every point of `J`, points of
`Z` included, has a punctured neighbourhood free of `Z`), and at every `z ∈ Z` the one-sided limits of `R` exist and
differ by an element of the subgroup `Λ`, then `f` has an antiderivative `F` on all of `J`, and
`F − R` takes values in one coset of `Λ` on `J \ Z`. -/
theorem cross_global {J Z : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f R : ℝ → ℝ}
    (hf : ContinuousOn f J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (hR : ∀ t ∈ J \ Z, HasDerivAt R (f t) t) (Λ : AddSubgroup ℝ)
    (hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ Λ) :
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
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLm t htJ htZ)
        have h2 : Tendsto G (𝓝[<] t) (𝓝 (G y)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show t - ε < t by linarith)] with w hw
          exact const_Ioo hl hy hw
        exact tendsto_nhds_unique h2 h1
      have hGr : ∀ y ∈ Set.Ioo t (t + ε), G y = F t - Lp t := by
        intro y hy
        have h1 : Tendsto G (𝓝[>] t) (𝓝 (F t - Lp t)) :=
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLp t htJ htZ)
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
        have := Λ.neg_mem (hΛ t htJ htZ)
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


/-! ## Helpers for the instance -/

/-- Where every point of `J` has a punctured neighbourhood free of `Z`, `J \ Z` is open. -/
theorem open_diff {J Z : Set ℝ} (hJo : IsOpen J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) :
    IsOpen (J \ Z) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h1 : ∀ᶠ y in 𝓝 t, y ∉ Z := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hZd t ht.1)] with y hy
    by_cases hyt : y = t
    · rw [hyt]; exact ht.2
    · exact hy hyt
  filter_upwards [h1, hJo.mem_nhds ht.1] with y h1 h2 using ⟨h2, h1⟩

theorem list_sum_fin {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- **A6c-C (the conditions imply continuity).** Where ADR 0026's conditions hold on an open `J`,
the real integrand `t ↦ realValAt t e` is continuous on `J` (indeed the real part of a function
analytic at each point). -/
theorem integrand_continuousOn (e : Risch.Build.Expr) {J : Set ℝ} (hJo : IsOpen J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ContinuousOn (fun t => Risch.Interval.realValAt t e) J := by
  intro t ht
  obtain ⟨hF, -, -⟩ := Risch.Analytic.A6b.integrand_real e (hcond t ht)
  have hc : ContinuousAt (fun s : ℝ => (Risch.Analytic.cval (Risch.Analytic.toK e) s).re) t :=
    Complex.continuous_re.continuousAt.comp
      (hF.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [hJo.mem_nhds ht] with s hs
  obtain ⟨-, -, hv⟩ := Risch.Analytic.A6b.integrand_real e (hcond s hs)
  simp [hv]


/-! ## Slots: the certificate's terms as one finite family -/

section Slots

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open scoped Differential
open Classical

variable {n : ℕ} {T : Tower n} {f₀ : Lvl n}

/-- One slot per log term (by position) and one per distinct root-sum value and root. -/
abbrev Slot (c : TowerIntegralCert T f₀) := Fin c.logs.length ⊕ (Σ _ : RootSumX n, ℂ)

noncomputable def slots (c : TowerIntegralCert T f₀) : Finset (Slot c) :=
  Finset.univ.disjSum (c.roots.toFinset.sigma fun rs => rootsC rs)

/-- A log term's coefficient; a root-sum slot's is `(multiplicity of rs)·α`. -/
noncomputable def coef (c : TowerIntegralCert T f₀) : Slot c → ℂ :=
  Sum.elim (fun i => (((c.logs.get i).1 : ℚ) : ℂ)) (fun x => (c.roots.count x.1 : ℂ) * x.2)

def slotFun {β : Type*} (c : TowerIntegralCert T f₀) (U : Lvl n → β) (S : RootSumX n → ℂ → β) :
    Slot c → β :=
  Sum.elim (fun i => U (c.logs.get i).2) (fun x => S x.1 x.2)

theorem rootSum_slots {M : Type*} [AddCommMonoid M] (c : TowerIntegralCert T f₀)
    (g : RootSumX n → ℂ → M) :
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, g rs α).sum =
      ∑ x ∈ c.roots.toFinset.sigma (fun rs => rootsC rs), c.roots.count x.1 • g x.1 x.2 := by
  rw [Finset.sum_list_map_count, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun rs _ => Finset.smul_sum

/-- D-G in slot form. -/
theorem realForm_slots (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ)
    (S : RootSumX n → ℂ → ℝ → ℂ) (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) :
    realForm c V U S θ t = (V t).re + ∑ i ∈ slots c, ((coef c i).re *
      Real.log ‖slotFun c U S i t‖ - (coef c i).im * slotFun c (fun _ => fun _ => 0) θ i t) := by
  simp only [realForm, slots, Finset.sum_disjSum, add_assoc]
  congr 1
  congr 1
  · rw [list_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coef, slotFun]
  · rw [rootSum_slots]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [coef, slotFun, Sum.elim_inr, nsmul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero]
    ring

/-- The jump lattice in slot form: only root-sum slots contribute, with their multiplicity. -/
theorem jump_slots (c : TowerIntegralCert T f₀) (k : Slot c → ℤ) :
    ∑ i ∈ slots c, (k i : ℝ) * (coef c i).im =
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k (Sum.inr ⟨rs, α⟩) : ℝ) * α.im).sum := by
  rw [rootSum_slots, slots, Finset.sum_disjSum]
  simp only [coef, Sum.elim_inl, Sum.elim_inr, Complex.ratCast_im, mul_zero, Finset.sum_const_zero,
    zero_add, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    nsmul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => by ring


theorem mk_sum_mero {ι : Type*} (z : ℂ) (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, MeromorphicAt (F i) z) :
    ∑ i ∈ s, mk z (F i) (hF i) =
      mk z (fun w => ∑ i ∈ s, F i w) (MeromorphicAt.fun_sum fun i _ => hF i) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, mk_add, mk_eq_mk]
    exact Filter.Eventually.of_forall fun w => by simp [Finset.sum_insert ha]

theorem logDeriv_mk {z : ℂ} {A : ℂ → ℂ} (hA : MeromorphicAt A z) :
    Differential.logDeriv (mk z A hA) = mk z (logDeriv A) hA.logDeriv := by
  rw [Differential.logDeriv, div_eq_mul_inv, deriv_mk, mk_inv', mk_mul, mk_eq_mk]
  exact Filter.Eventually.of_forall fun w => by simp [logDeriv_apply, div_eq_mul_inv]

/-- S14′'s identity in slot form, at any differential map into `M z`. -/
theorem germ_slots (c : TowerIntegralCert T f₀) (z : ℂ) (φ : Lvl n →+* M z) :
    (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum =
    ∑ i ∈ slots c, algebraMap ℂ (M z) (coef c i) *
      Differential.logDeriv (slotFun c (fun u => φ u) (rootArg z φ) i) := by
  rw [slots, Finset.sum_disjSum, list_sum_fin, rootSum_slots]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [coef, slotFun, map_ratCast]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [coef, slotFun, Sum.elim_inr, nsmul_eq_mul, map_mul, map_natCast]
    ring

/-- The germ identity at `z` as a function identity on a punctured neighbourhood. -/
theorem fun_identity (c : TowerIntegralCert T f₀) {z : ℂ} (φ : Lvl n →+* M z)
    (hid : φ f₀ = (φ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z) α * Differential.logDeriv (rootArg z φ rs α)).sum)
    {Fe Av : ℂ → ℂ} (hFe : MeromorphicAt Fe z) (hAv : MeromorphicAt Av z)
    (A : Slot c → ℂ → ℂ) (hA : ∀ i, MeromorphicAt (A i) z)
    (eFe : mk z Fe hFe = φ f₀) (eAv : mk z Av hAv = φ c.v)
    (eA : ∀ i, mk z (A i) (hA i) = slotFun c (fun u => φ u) (rootArg z φ) i) :
    Fe =ᶠ[𝓝[≠] z] fun w => deriv Av w + ∑ i ∈ slots c, coef c i * logDeriv (A i) w := by
  rw [add_assoc, germ_slots] at hid
  have hterm : ∀ i, algebraMap ℂ (M z) (coef c i) *
      Differential.logDeriv (slotFun c (fun u => φ u) (rootArg z φ) i) =
      mk z (fun w => coef c i * logDeriv (A i) w) ((MeromorphicAt.const _ z).mul (hA i).logDeriv) := by
    intro i
    rw [← eA i, logDeriv_mk]
    rfl
  simp only [hterm] at hid
  rw [mk_sum_mero z (slots c) (fun i w => coef c i * logDeriv (A i) w)
    (fun i => (MeromorphicAt.const _ z).mul (hA i).logDeriv), ← eAv, deriv_mk, mk_add, ← eFe,
    mk_eq_mk] at hid
  exact hid


/-- Coherence at a point: one function `A`, meromorphic at `z`, whose germs are the family's at
`z` and near it. -/
theorem coh_at {I : Set ℝ} {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) {z : ℝ} (hz : z ∈ I) :
    ∃ A : ℂ → ℂ, ∃ hA : MeromorphicAt A (z : ℂ), p z hz = mk (z : ℂ) A hA ∧
      ∀ᶠ s in 𝓝 z, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A (s : ℂ), p s hs = mk (s : ℂ) A h := by
  obtain ⟨A, hA⟩ := hp z hz
  obtain ⟨hAz, e⟩ := hA.self_of_nhds hz
  exact ⟨A, hAz, e, hA⟩

/-- A representative agrees with the coherent function near `z` (punctured), on `K`. -/
theorem rep_agree {I K : Set ℝ} (hKI : K ⊆ I) {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} {z : ℝ}
    {A : ℂ → ℂ} (hAz : MeromorphicAt A (z : ℂ))
    (hnear : ∀ᶠ s in 𝓝 z, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A (s : ℂ), p s hs = mk (s : ℂ) A h)
    {V : ℝ → ℂ} (hV : RealRep K (fun s hs => p s (hKI hs)) V) :
    ∀ᶠ t : ℝ in 𝓝[≠] z, t ∈ K → V t = A t := by
  filter_upwards [nhdsWithin_le_nhds hnear, ev_real_punct hAz.eventually_analyticAt]
    with t ht hAt htK
  obtain ⟨g, hg, eg, hVg⟩ := hV t htK
  obtain ⟨hAm, eA⟩ := ht (hKI htK)
  rw [hVg.self_of_nhds]
  have : mk (t : ℂ) g hg.meromorphicAt = mk (t : ℂ) A hAt.meromorphicAt := by
    rw [← eg]; exact eA
  exact (eq_nhds_of_mk hg hAt this).self_of_nhds

theorem RealRep.restrict {J Z : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V : ℝ → ℂ}
    (hV : RealRep J p V) : RealRep (J \ Z) (fun s hs => p s hs.1) V := fun t ht => hV t ht.1

/-- The lattice of real-form jumps, `{−2π·Σ kᵢ·Im coefᵢ}`, as the range of a hom. -/
noncomputable def lamHom (c : TowerIntegralCert T f₀) : (Slot c → ℤ) →+ ℝ where
  toFun k := -(2 * Real.pi) * ∑ i ∈ slots c, (k i : ℝ) * (coef c i).im
  map_zero' := by simp
  map_add' k k' := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ring

theorem punct_mem_diff {J Z : Set ℝ} (hJo : IsOpen J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    {z : ℝ} (hz : z ∈ J) : ∀ᶠ t in 𝓝[≠] z, t ∈ J \ Z := by
  filter_upwards [hZd z hz, nhdsWithin_le_nhds (hJo.mem_nhds hz)] with t h1 h2 using ⟨h2, h1⟩

end Slots

/-! ## D-Λ: the jump lattice (one shared definition; the lead, U-2) -/

section Lattice

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build
open Classical

variable {n : ℕ} {T : Tower n} {f₀ : Lvl n}

/-- The jump of the real form when every argument `θ_{rs,α}` is shifted by `2π·k rs α`:
`−2π·Σ_{rs ∈ c.roots} Σ_{α ∈ rootsC rs} k rs α·Im α` (the list sum carries multiplicities). -/
noncomputable def jumpHom (c : TowerIntegralCert T f₀) : (RootSumX n → ℂ → ℤ) →+ ℝ where
  toFun k := -(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.im).sum
  map_zero' := by simp
  map_add' k k' := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, List.sum_map_add]
    ring

/-- **D-Λ (for sign-off).** The real form's jump lattice: the range of `jumpHom`. -/
noncomputable def jumpLattice (c : TowerIntegralCert T f₀) : AddSubgroup ℝ := (jumpHom c).range

theorem list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_mul_left {α : Type*} (l : List α) (a : ℝ) (f : α → ℝ) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Shifting the arguments at `t` by `2π·m` adds `jumpHom c m` to the real form at `t`. -/
theorem realForm_shift (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ)
    (S : RootSumX n → ℂ → ℝ → ℂ) (θ θ' : RootSumX n → ℂ → ℝ → ℝ) (m : RootSumX n → ℂ → ℤ) (t : ℝ)
    (h : ∀ rs α, θ' rs α t = θ rs α t + 2 * Real.pi * m rs α) :
    realForm c V U S θ' t = realForm c V U S θ t + jumpHom c m := by
  simp only [realForm, jumpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  have : ∀ rs : RootSumX n, (∑ α ∈ rootsC rs, (α.re * Real.log ‖S rs α t‖ -
      α.im * (θ rs α t + 2 * Real.pi * (m rs α : ℝ)))) =
      (∑ α ∈ rootsC rs, (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)) -
        2 * Real.pi * ∑ α ∈ rootsC rs, (m rs α : ℝ) * α.im := fun rs => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  simp only [this]
  rw [list_sum_sub, list_sum_mul_left]
  ring

theorem realForm_congr_at (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ)
    (S : RootSumX n → ℂ → ℝ → ℂ) (θ θ' : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ)
    (h : ∀ rs α, θ' rs α t = θ rs α t) : realForm c V U S θ' t = realForm c V U S θ t := by
  simp only [realForm, h]

/-- **A6c-X (exactness; the lead, U-2).** At a point `z` of `Z` in `J` (`Z` closed and discrete in
`J`), every element `λ` of the jump lattice is reached by shifting the arguments by `2π·k` on one
side of `z`: there are arguments `θ'`, continuous on `J \ Z` where `θ` is, equal to `θ` on the left of
`z` and to `θ + 2π·k` on the right, so that the real form is unchanged on the left and moved by `λ` on
the right. -/
theorem jump_exact {J Z : Set ℝ} (hJo : IsOpen J) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (c : TowerIntegralCert T f₀) (V : ℝ → ℂ) (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    {z : ℝ} (hzJ : z ∈ J) (hzZ : z ∈ Z) {l : ℝ} (hl : l ∈ jumpLattice c) :
    ∃ θ' : RootSumX n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo z (z + ε), realForm c V U S θ' t = realForm c V U S θ t + l) ∧
        (∀ t ∈ Set.Ioo (z - ε) z, realForm c V U S θ' t = realForm c V U S θ t) := by
  obtain ⟨m, hm⟩ := hl
  have hJZo : IsOpen (J \ Z) := open_diff hJo hZd
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (punct_mem_diff hJo hZd hzJ))
  have hr : Set.Ioo z (z + ε) ⊆ J \ Z := fun t ht =>
    hεP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1.ne'
  set C := connectedComponentIn (J \ Z) (z + ε / 2) with hC
  have hrC : Set.Ioo z (z + ε) ⊆ C :=
    isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hr
  have hlC : ∀ t, t < z → t ∉ C := by
    intro t ht htC
    have hmid : z + ε / 2 ∈ Set.Ioo z (z + ε) := ⟨by linarith, by linarith⟩
    have hzC : z ∈ C := isPreconnected_connectedComponentIn.ordConnected.out htC
      (hrC hmid) ⟨ht.le, by linarith⟩
    exact (connectedComponentIn_subset _ _ hzC).2 hzZ
  set θ' : RootSumX n → ℂ → ℝ → ℝ := fun rs α t =>
    θ rs α t + if t ∈ C then 2 * Real.pi * m rs α else 0 with hθ'
  refine ⟨θ', fun rs hrs α hα him => ?_, ε, hε, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hc1, hc2⟩ := hθ rs hrs α hα him
    refine ⟨hc1.add fun y hy => ?_, fun y hy => ?_⟩
    · -- the indicator of a component is locally constant on `J \ Z`
      by_cases hyC : y ∈ C
      · refine ((continuousAt_const (y := 2 * Real.pi * (m rs α : ℝ))).congr ?_).continuousWithinAt
        filter_upwards [hJZo.connectedComponentIn.mem_nhds hyC] with w hw
        have hwC : w ∈ C := hw
        simp only [hwC, ↓reduceIte]
      · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
        filter_upwards [hJZo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)] with w hw
        have hwC : w ∉ C := fun hwC => hyC (by
          rw [hC, connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
          exact mem_connectedComponentIn hy)
        simp only [hwC, ↓reduceIte]
    · have hE : Complex.exp ((θ' rs α y : ℂ) * Complex.I) =
          Complex.exp ((θ rs α y : ℂ) * Complex.I) := by
        by_cases hyC : y ∈ C
        · simp only [hθ', hyC, ↓reduceIte]
          push_cast
          rw [add_mul, Complex.exp_add,
            show 2 * (Real.pi : ℂ) * (m rs α : ℂ) * Complex.I =
              (m rs α : ℂ) * (2 * Real.pi * Complex.I) by ring,
            Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · simp [hθ', hyC]
      rw [hE]
      exact hc2 y hy
  · rw [← hm]
    exact realForm_shift c V U S θ θ' m t fun rs α => by simp [hθ', hrC ht]
  · exact realForm_congr_at c V U S θ θ' t fun rs α => by simp [hθ', hlC t ht.2]

end Lattice

/-! ## A6c-R: the instance for `integrateExpr` -/

section Instance

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open scoped Differential
open Classical

/-- **A6c-S∀ (the ∀ form, structure form).** For any certificate `c` that `checkTowerIntegral`
accepts on the run's tower and top value: on
any open preconnected `J` where ADR 0026's conditions hold, for any family of the run's maps on
`J`, any set `Z` closed and discrete in `J` (every point of `J`, points of `Z` included, has a punctured
neighbourhood free of `Z`; for instance the excluded points, `exclSet_discrete`), any representatives
of `v`, the log arguments and the root-sum terms on `J \ Z`, nonzero there, and any continuous arguments on
`J \ Z` of the terms at non-real roots: the real integrand has an antiderivative `F` on all of
`J`, and between any two points of `J \ Z`, `F − G_ℝ` changes by `−2π·Σ_rs Σ_α k_{rs,α}·Im α`
with integers `k` (keyed by the root-sum value and root; the list sum carries multiplicities). -/
theorem realForm_cross_struct (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c := by
  have hJZo := open_diff hJo hZd
  -- off `Z`: A6b-S on the open set `J \ Z`
  have hR : ∀ t ∈ J \ Z, HasDerivAt (realForm c V U S θ) (realValAt t e) t :=
    realForm_hasDerivAt_struct e o c hc (J \ Z) hJZo (fun s hs => hcond s hs.1)
      (fun s hs => φ s hs.1) (fun s hs => hφ s hs.1) (fun s hs => htop s hs.1) V U S θ
      hV hU hS hU0 hS0 hθ
  -- the jumps at the points of `Z` in `J`
  have hcoh := run_coherent e rc o h J hcond φ hφ
  have hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto (realForm c V U S θ) (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto (realForm c V U S θ) (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ (lamHom c).range := by
    intro z hzJ _
    -- the coherent functions at `z`
    obtain ⟨Av, hAvm, eAv, hAvn⟩ := coh_at (hcoh c.v) hzJ
    have hslot : ∀ i : Slot c, CohF J fun s hs =>
        slotFun c (fun u => φ s hs u) (rootArg (s : ℂ) (φ s hs)) i := by
      rintro (i | x)
      · exact hcoh _
      · exact rootArg_coherent J φ hcoh x.1 x.2
    choose A hAm eA hAn using fun i => coh_at (hslot i) hzJ
    obtain ⟨hFe, eFe, -⟩ := integrand_real e (hcond z hzJ)
    -- the germ identity at `z`, then as functions
    have hid0 : φ z hzJ o.top = (φ z hzJ c.v)′ +
        (c.logs.map fun cu => ((cu.1 : ℚ) : M (z : ℂ)) *
          Differential.logDeriv (φ z hzJ cu.2)).sum +
        (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M (z : ℂ)) α *
          Differential.logDeriv (rootArg (z : ℂ) (φ z hzJ) rs α)).sum := by
      have := checkTowerIntegral_sound_gen o.T c hc (φ z hzJ) (hφ z hzJ).1 (C := ℂ)
        (const_deriv (z : ℂ))
      rw [this]
      rfl
    have hid := fun_identity c (φ z hzJ) hid0 hFe.meromorphicAt hAvm A hAm
      (by rw [htop, eFe]) eAv.symm (fun i => (eA i).symm)
    -- finite orders
    have hord : ∀ i ∈ slots c, MeromorphicAt (A i) z ∧ meromorphicOrderAt (A i) z ≠ ⊤ := by
      intro i hi
      refine ⟨hAm i, fun htop' => ?_⟩
      have h0 : mk (z : ℂ) (A i) (hAm i) = 0 :=
        (mk_eq_mk (z : ℂ) (hAm i) (MeromorphicAt.const 0 _)).2 (meromorphicOrderAt_eq_top_iff.1 htop')
      rw [← eA i] at h0
      rcases i with i | x
      · exact logArg_ne_zero c hc (φ z hzJ) _ (List.get_mem _ _) h0
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          exact rootArg_ne_zero (z : ℂ) c hc (φ z hzJ) x'.1 (List.mem_toFinset.1 h1) x'.2 h2 h0
    -- a punctured interval around `z` inside `J \ Z`
    have hpd := punct_mem_diff hJo hZd hzJ
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpd)
    have hIl : Set.Ioo (z - ε) z ⊆ J \ Z := fun t ht =>
      hεP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.2.ne
    have hIr : Set.Ioo z (z + ε) ⊆ J \ Z := fun t ht =>
      hεP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1.ne'
    -- the real representatives agree with the coherent functions near `z`
    have hVr : ∀ᶠ t : ℝ in 𝓝[≠] z, V t = Av t := by
      filter_upwards [rep_agree Set.sdiff_subset hAvm hAvn hV, hpd] with t h1 h2 using h1 h2
    have hUr : ∀ i ∈ slots c, ∀ᶠ t : ℝ in 𝓝[≠] z, slotFun c U S i t = A i t := by
      rintro (i | x) hi
      · filter_upwards [rep_agree Set.sdiff_subset (hAm (Sum.inl i)) (hAn (Sum.inl i))
          (hU (c.logs.get i) (List.get_mem _ _)), hpd] with t h1 h2 using h1 h2
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          filter_upwards [rep_agree Set.sdiff_subset (hAm (Sum.inr x')) (hAn (Sum.inr x'))
            (hS x'.1 (List.mem_toFinset.1 h1) x'.2 h2), hpd] with t h1 h2 using h1 h2
    -- continuous arguments on each side
    have hθs : ∀ I ⊆ J \ Z, ∀ i ∈ slots c, (coef c i).im ≠ 0 →
        ContArg I (slotFun c U S i) (slotFun c (fun _ _ => 0) θ i) := by
      rintro I hI (i | x) hi him
      · exact absurd (by simp [coef]) him
      · rcases Finset.mem_disjSum.1 hi with ⟨a, -, ha⟩ | ⟨x', hx', hxx⟩
        · cases ha
        · obtain rfl := Sum.inr_injective hxx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx'
          have hα : x'.2.im ≠ 0 := by
            intro h0; apply him; simp [coef, Complex.mul_im, h0]
          have := hθ x'.1 (List.mem_toFinset.1 h1) x'.2 h2 hα
          exact ⟨this.1.mono hI, fun t ht => this.2 t (hI ht)⟩
    obtain ⟨Lm, Lp, hLm, hLp, k, hk⟩ := cross_real (slots c) (coef c) hFe hAvm hord hid V hVr
      (slotFun c U S) hUr (slotFun c (fun _ _ => 0) θ) (show z - ε < z by linarith)
      (show z < z + ε by linarith) (hθs _ hIl) (hθs _ hIr)
    have hRe : realForm c V U S θ = fun t => (V t).re + ∑ i ∈ slots c, ((coef c i).re *
        Real.log ‖slotFun c U S i t‖ - (coef c i).im * slotFun c (fun _ _ => 0) θ i t) :=
      funext (realForm_slots c V U S θ)
    exact ⟨Lm, Lp, hRe ▸ hLm, hRe ▸ hLp, k, hk.symm⟩
  obtain ⟨F, hF, hFΛ⟩ := cross_global hJo hJc (integrand_continuousOn e hJo hcond) hZd hR
    (lamHom c).range hjump
  refine ⟨F, hF, fun t ht => const_near hJZo (fun y hy => by
    have := (hF y hy.1).sub (hR y hy); rwa [sub_self] at this) ht, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  obtain ⟨k, hk⟩ := hFΛ t₁ ht₁ t₂ ht₂
  refine ⟨fun rs α => k (Sum.inr ⟨rs, α⟩), ?_⟩
  rw [← hk]
  show _ = -(2 * Real.pi) * ∑ i ∈ slots c, (k i : ℝ) * (coef c i).im
  rw [jump_slots]
  rfl


/-- **A6c-R∀ (the ∀ form).** If `integrateExpr e` answers `integral` with certificate `c`, then on
any open preconnected `J` where ADR 0026's conditions hold, for any family of the run's maps on
`J`, any set `Z` closed and discrete in `J` (every point of `J`, points of `Z` included, has a punctured
neighbourhood free of `Z`; for instance the excluded points, `exclSet_discrete`), any representatives
of `v`, the log arguments and the root-sum terms on `J \ Z`, nonzero there, and any continuous arguments on
`J \ Z` of the terms at non-real roots: the real integrand has an antiderivative `F` on all of
`J`, and between any two points of `J \ Z`, `F − G_ℝ` changes by `−2π·Σ_rs Σ_α k_{rs,α}·Im α`
with integers `k` (keyed by the root-sum value and root; the list sum carries multiplicities). -/
theorem realForm_cross (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
        F y - realForm c V U S θ y = F t - realForm c V U S θ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
        (F t₂ - realForm c V U S θ t₂) - (F t₁ - realForm c V U S θ t₁) ∈ jumpLattice c := by
  -- `hr` ties `c` to the run's answer (rule 9c); the proof needs only `hc` (A6c-S∀).
  have _ := hr
  exact realForm_cross_struct e rc o h c hc J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU hS hU0
    hS0 hθ

/-- **A6c-S∃ (the ∃ form, structure form).** With the hypotheses of `realForm_cross_struct`: some
continuous arguments `θ'` on `J \ Z` (the given ones shifted by `2π·(integer step functions)`,
keyed by root-sum value and root as D-G's) make the certificate's real form `G_ℝ` the restriction
to `J \ Z` of one antiderivative of the real integrand on the whole interval `J`. -/
theorem realForm_cross_exists_struct (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t := by
  have hJZo := open_diff hJo hZd
  obtain ⟨F, hF, -, hΛ⟩ := realForm_cross_struct e rc o h c hc J hJo hJc hcond φ hφ htop Z hZd V U S θ
    hV hU hS hU0 hS0 hθ
  set R := realForm c V U S θ
  have hR : ∀ t ∈ J \ Z, HasDerivAt R (realValAt t e) t :=
    realForm_hasDerivAt_struct e o c hc (J \ Z) hJZo (fun s hs => hcond s hs.1)
      (fun s hs => φ s hs.1) (fun s hs => hφ s hs.1) (fun s hs => htop s hs.1) V U S θ
      hV hU hS hU0 hS0 hθ
  have hFR : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - R y = F t - R t := fun t ht =>
    const_near hJZo (fun y hy => by
      have := (hF y hy.1).sub (hR y hy); rwa [sub_self] at this) ht
  obtain ⟨n, C, hn, hnF⟩ := cross_exists_shift (slots c) (coef c) hFR fun t₁ ht₁ t₂ ht₂ => by
    obtain ⟨k, hk⟩ := hΛ t₁ ht₁ t₂ ht₂
    exact ⟨Sum.elim (fun _ => 0) (fun x => k x.1 x.2), by rw [← hk, jump_slots]; rfl⟩
  set θ' : RootSumX o.n → ℂ → ℝ → ℝ := fun rs α t => θ rs α t + 2 * Real.pi * n t (Sum.inr ⟨rs, α⟩)
  refine ⟨θ', fun rs hrs α hα him => ?_, fun t => F t - C, fun t ht => (hF t ht).sub_const C,
    fun t ht => ?_⟩
  · obtain ⟨hc1, hc2⟩ := hθ rs hrs α hα him
    refine ⟨hc1.add (continuousOn_const.mul ?_), fun t ht => ?_⟩
    · intro t ht
      refine ((continuousAt_const (y := ((n t (Sum.inr ⟨rs, α⟩) : ℤ) : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [hn t ht] with y hy
      rw [hy]
    · have h1 : Complex.exp (2 * Real.pi * (n t (Sum.inr ⟨rs, α⟩) : ℂ) * Complex.I) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * (n t (Sum.inr ⟨rs, α⟩) : ℂ) * Complex.I =
          (n t (Sum.inr ⟨rs, α⟩) : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hE : Complex.exp ((θ' rs α t : ℂ) * Complex.I) =
          Complex.exp ((θ rs α t : ℂ) * Complex.I) := by
        show Complex.exp (((θ rs α t + 2 * Real.pi * n t (Sum.inr ⟨rs, α⟩) : ℝ) : ℂ) *
          Complex.I) = _
        push_cast
        rw [add_mul, Complex.exp_add, h1, mul_one]
      rw [hE]
      exact hc2 t ht
  · show F t - C = _
    rw [hnF t ht, realForm_slots, show R t = _ from realForm_slots c V U S θ t, add_sub_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with i | x
    · simp [coef, slotFun]
    · simp only [slotFun, Sum.elim_inr, θ']
      ring

/-- **A6c-R∃ (the ∃ form; the headline).** With the hypotheses of `realForm_cross`: some
continuous arguments `θ'` on `J \ Z` (the given ones shifted by `2π·(integer step functions)`,
keyed by root-sum value and root as D-G's) make the certificate's real form `G_ℝ` the restriction
to `J \ Z` of one antiderivative of the real integrand on the whole interval `J`. -/
theorem realForm_cross_exists (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
        ∀ t ∈ J \ Z, F t = realForm c V U S θ' t := by
  have _ := hr
  exact realForm_cross_exists_struct e rc o h c hc J hJo hJc hcond φ hφ htop Z hZd V U S θ hV hU
    hS hU0 hS0 hθ


/-! ## A6c-E: the hypotheses can be met (review G-2) -/

/-- Continuous arguments on any open `J ⊆ ℝ`: on each connected component (an open interval) by
A6b-E, glued (review G-2; ADR 0050 Q3's per-component version). -/
theorem contArg_exists_open (J : Set ℝ) (hJ : IsOpen J) (S : ℝ → ℂ) (hS : ContinuousOn S J)
    (hS0 : ∀ t ∈ J, S t ≠ 0) : ∃ θ : ℝ → ℝ, ContArg J S θ := by
  classical
  let Θ : Set ℝ → ℝ → ℝ := fun K => if h : ∃ θ', ContArg K S θ' then h.choose else fun _ => 0
  have hΘ : ∀ t ∈ J, ContArg (connectedComponentIn J t) S (Θ (connectedComponentIn J t)) := by
    intro t _
    have hK := hJ.connectedComponentIn (x := t)
    have h : ∃ θ', ContArg (connectedComponentIn J t) S θ' :=
      contArg_exists _ hK isPreconnected_connectedComponentIn.ordConnected.convex S
        (hS.mono (connectedComponentIn_subset J t))
        (fun y hy => hS0 y (connectedComponentIn_subset J t hy))
    simp only [Θ, h, ↓reduceDIte]; exact h.choose_spec
  refine ⟨fun t => if t ∈ J then Θ (connectedComponentIn J t) t else 0, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hK := hJ.connectedComponentIn (x := t)
    have hc : ContinuousAt (Θ (connectedComponentIn J t)) t :=
      (hΘ t ht).1.continuousAt (hK.mem_nhds (mem_connectedComponentIn ht))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hK.mem_nhds (mem_connectedComponentIn ht)] with y hy
    have hyJ : y ∈ J := connectedComponentIn_subset J t hy
    simp only [hyJ, ↓reduceIte, ← connectedComponentIn_eq hy]
  · simp only [ht, ↓reduceIte]
    exact (hΘ t ht).2 t (mem_connectedComponentIn ht)

/-- **D-Z (the excluded set; for sign-off as it appears in A6c-E).** The points of `J` where some log
argument or root-sum term has no local logarithm for the given map. -/
def exclSet {n : ℕ} {T : Tower n} {f₀ : Lvl n} (J : Set ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ))) (c : TowerIntegralCert T f₀) : Set ℝ :=
  {s | ∃ hs : s ∈ J,
    (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2) ∨
    (∃ rs ∈ c.roots, ∃ α ∈ rootsC rs,
      ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α)}

/-- **A6c-E1.** For a checked certificate, an open `J` with ADR 0026's conditions and any family of
the run's maps, the excluded set is closed and discrete in `J`: every point of `J` has a punctured
neighbourhood free of it (from ADR 0049's A6-ZR). -/
theorem exclSet_discrete (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c := by
  obtain ⟨hlog, hroot⟩ := run_branches_codiscrete e rc o h c hc J hJo hcond φ hφ
  intro x hx
  have hl : ∀ᶠ t in 𝓝[≠] x, ∀ cu ∈ c.logs.toFinset, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = φ t hs cu.2 := by
    refine (Filter.eventually_all_finset _).2 fun cu hcu => ?_
    have := (mem_codiscreteWithin.1 (hlog cu (List.mem_toFinset.1 hcu)) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  have hr : ∀ᶠ t in 𝓝[≠] x, ∀ rs ∈ c.roots.toFinset, ∀ α ∈ rootsC rs, t ∈ J →
      ∀ hs : t ∈ J, ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = rootArg (t : ℂ) (φ t hs) rs α := by
    refine (Filter.eventually_all_finset _).2 fun rs hrs => ?_
    refine (Filter.eventually_all_finset _).2 fun α hα => ?_
    have := (mem_codiscreteWithin.1 (hroot rs (List.mem_toFinset.1 hrs) α hα) x hx)
    filter_upwards [Filter.disjoint_principal_right.1 this] with t ht htJ
    by_contra hne
    exact ht ⟨htJ, hne⟩
  filter_upwards [hl, hr] with t hl hr
  rintro ⟨htJ, (⟨cu, hcu, hne⟩ | ⟨rs, hrs, α, hα, hne⟩)⟩
  · exact hne (hl cu (List.mem_toFinset.2 hcu) htJ htJ)
  · exact hne (hr rs (List.mem_toFinset.2 hrs) α hα htJ htJ)

theorem CohF.restrict {J Z : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} (hp : CohF J p) :
    CohF (J \ Z) (fun s hs => p s hs.1) := fun r hr => by
  obtain ⟨A, hA⟩ := hp r hr.1
  exact ⟨A, hA.mono fun s hs hsJ => hs hsJ.1⟩

/-- **A6c-E (the hypotheses of A6c-S/R can be met).** For a checked certificate, an open `J` with
ADR 0026's conditions and any family of the run's maps, with `Z` the excluded set: representatives of
`v`, the log arguments and the root-sum terms on `J \ Z` exist, nonzero there, and continuous
arguments of every root-sum term on `J \ Z`. -/
theorem cross_reps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJo : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) :
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
      (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ exclSet J φ c, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ exclSet J φ c, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) := by
  classical
  set Z := exclSet J φ c
  have hJZ : IsOpen (J \ Z) := open_diff hJo (exclSet_discrete e rc o h c hc J hJo hcond φ hφ)
  have hcoh := run_coherent e rc o h J hcond φ hφ
  -- off `Z` every term has a branch
  have hlb : ∀ s (hs : s ∈ J \ Z), ∀ cu ∈ c.logs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 cu.2 := fun s hs cu hcu => by
    by_contra hne; exact hs.2 ⟨hs.1, .inl ⟨cu, hcu, hne⟩⟩
  have hrb : ∀ s (hs : s ∈ J \ Z), ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs.1) rs α :=
    fun s hs rs hrs α hα => by
      by_contra hne; exact hs.2 ⟨hs.1, .inr ⟨rs, hrs, α, hα, hne⟩⟩
  have hfree : ∀ s (hs : s ∈ J \ Z), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs.1) c ℓ ∧ RootBranches (s : ℂ) (φ s hs.1) c ρ := fun s hs => by
    refine ⟨fun a => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs.1 a then h.choose else 0,
      fun rs α => if h : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs.1) rs α
        then h.choose else 0, fun cu hcu => ?_, fun rs hrs α hα => ?_⟩
    · have h := hlb s hs cu hcu
      simp only [h, ↓reduceDIte]; exact h.choose_spec
    · have h := hrb s hs rs hrs α hα
      simp only [h, ↓reduceDIte]; exact h.choose_spec
  have hvA : ∀ s (hs : s ∈ J \ Z), φ s hs.1 c.v ∈ AnG (s : ℂ) := fun s hs => by
    obtain ⟨ℓ, ρ, hℓ, hρ⟩ := hfree s hs
    obtain ⟨hF, hev, -⟩ := integrand_real e (hcond s hs.1)
    have hd := integral_germ_struct e o c hc (s : ℂ) _ (φ s hs.1) (hφ s hs.1) (htop s hs.1) ℓ ρ
      hℓ hρ
    rw [hev] at hd
    exact v_mem_AnG c (φ s hs.1) ℓ ρ hℓ hρ (anG_of_deriv _ hF hd)
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J \ Z), φ s hs.1 cu.2 ∈ AnG (s : ℂ) :=
    fun cu hcu s hs => by
      obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hlb s hs cu hcu)
      exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s (hs : s ∈ J \ Z),
      rootArg (s : ℂ) (φ s hs.1) rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 (hrb s hs rs hrs α hα)
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh c.v)) hvA
  let U : Lvl o.n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) U' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (hcoh cu.2)) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumX o.n → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) S' then h.choose
    else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α) := fun rs hrs α hα => by
    have h : ∃ S', RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) S' :=
      realRep_exists (J \ Z) hJZ _ (CohF.restrict (rootArg_coherent J φ hcoh rs α))
        (hrootA rs hrs α hα)
    simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0 := fun cu hcu s hs =>
    (hU cu hcu).ne_zero hs (hlb s hs cu hcu)
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0 := fun rs hrs α hα s hs =>
    (hS rs hrs α hα).ne_zero hs (hrb s hs rs hrs α hα)
  let θ : RootSumX o.n → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg (J \ Z) (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (J \ Z) (S rs α) (θ rs α) :=
    fun rs hrs α hα => by
      have h : ∃ θ', ContArg (J \ Z) (S rs α) θ' :=
        contArg_exists_open _ hJZ _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
      simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩

/-- The run's maps exist on any `J` where ADR 0026's conditions hold (A5a-R). -/
theorem run_maps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (J : Set ℝ)
    (hJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) := by
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hJ s hs)).2.1
  exact ⟨φ, fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2⟩

/-- **A6c-U (the unconditional corollary; review G-2, the lead's N-1).** If `integrateExpr e` answers
`integral`, then on any open interval `J` where ADR 0026's conditions hold, for **any** family of the
run's maps on `J` (they exist: `run_maps_exist`), the excluded set `Z` is closed and discrete in `J`, and
there are representatives on `J \ Z` and continuous arguments
on `J \ Z` such that the certificate's real form is the restriction to `J \ Z` of one
antiderivative of the real integrand on all of `J`. -/
theorem realForm_cross_unconditional (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) :
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
        (θ : RootSumX o.n → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ exclSet J φ c) (fun s hs => φ s hs.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ c)
          (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
          ContArg (J \ exclSet J φ c) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧
          ∀ t ∈ J \ exclSet J φ c, F t = realForm c V U S θ t := by
  have hZd := exclSet_discrete e rc o h c hc J hJo hcond φ hφ
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ :=
    cross_reps_exist e rc o h c hc J hJo hcond φ hφ htop
  obtain ⟨θ', hθ', F, hF, hFR⟩ := realForm_cross_exists e rc o h c hc hr J hJo hJc hcond φ hφ htop
    _ hZd V U S θ hV hU hS hU0 hS0 fun rs hrs α hα _ => hθ rs hrs α hα
  exact ⟨hZd, V, U, S, θ', hV, hU, hS, hθ', F, hF, hFR⟩

/-! ## Uniqueness and the definite integral (review M-2) -/

/-- **A6c-Uq.** On an open preconnected `J`, two antiderivatives of `f` differ by a constant. -/
theorem antideriv_unique {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f F G : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F (f t) t) (hG : ∀ t ∈ J, HasDerivAt G (f t) t) :
    ∃ C : ℝ, ∀ t ∈ J, F t = G t + C := by
  rcases J.eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => by simp [he] at ht⟩
  refine ⟨F t₀ - G t₀, fun t ht => ?_⟩
  have hd : ∀ y ∈ J, HasDerivAt (fun s => F s - G s) 0 y := fun y hy => by
    have := (hF y hy).sub (hG y hy); rwa [sub_self] at this
  have := IsOpen.is_const_of_deriv_eq_zero hJo hJc
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)
    ht ht₀
  linarith

/-- **A6c-DI (the definite integral).** With an antiderivative `F` of a function continuous on an
open preconnected `J`: `∫_a^b f = F b − F a` for `a, b ∈ J`. The read-off form is
`realForm_cross_integral`. -/
theorem cross_integral {J : Set ℝ} (hJc : IsPreconnected J) {f F : ℝ → ℝ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t) {a b : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) : ∫ x in a..b, f x = F b - F a := by
  have hsub : Set.uIcc a b ⊆ J := hJc.ordConnected.uIcc_subset ha hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hF x (hsub hx))
    ((hf.mono hsub).intervalIntegrable)


/-- **A6c-DIR (the definite integral read off the certificate; the lead, N-3).** With the hypotheses
of A6c-R∃: for the re-chosen arguments `θ'`, `∫_a^b realValAt · e = G_ℝ(θ')(b) − G_ℝ(θ')(a)` for all
`a, b ∈ J \ Z`. -/
theorem realForm_cross_integral (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) :
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ' rs α)) ∧
      ∀ a ∈ J \ Z, ∀ b ∈ J \ Z,
        ∫ x in a..b, realValAt x e = realForm c V U S θ' b - realForm c V U S θ' a := by
  obtain ⟨θ', hθ', F, hF, hFR⟩ := realForm_cross_exists e rc o h c hc hr J hJo hJc hcond φ hφ htop
    Z hZd V U S θ hV hU hS hU0 hS0 hθ
  refine ⟨θ', hθ', fun a ha b hb => ?_⟩
  rw [cross_integral hJc (integrand_continuousOn e hJo hcond) hF ha.1 hb.1, hFR a ha, hFR b hb]

end Instance

end Risch.Analytic.A6c
