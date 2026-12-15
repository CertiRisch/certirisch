import Risch.Analytic.Coverage

/-!
# ADR 0068, stage AC-2: analytic coverage, form (b) and the routed `integral` answers

* **AC-2c** `integrateRational_real_all`: `integrateRational`'s answer is one antiderivative on the whole pole-free
  interval, with no excluded points: a log argument `gcd(D, A − a·D′)` divides `D`, and a real zero of `D` inside a
  pole-free interval would make `A/D = f − v′` analytic there while `A(t) ≠ 0`.
* **AC-2a** `algAnti_interval`: A8-G form (b) on superelliptic curves: along A8-B's branch `branchFn` continued on
  an open interval `J`, an `AlgResult2` answer holding in every realization is one antiderivative of the integrand on
  `J`, up to locally constant jumps in `algJumpLattice` across the excluded set `exclAlg` (closed and discrete in `J`);
  `algLogs_exist` (non-vacuity), and the milestone corollaries `interval_M1`..`interval_M4_S3`. Definitions D-YJ,
  D-EF, D-CL, D-AF, D-ZA, D-ΛA signed off by the lead (ADR 0068 §10.7). The analytic layer: complex forms of A6c's
  crossing lemma (`cross_complex`) and global assembly (`cross_globalC`), and `contLog_hasDerivAt`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.AC1
open scoped Risch

local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-! ## AC-2c: `integrateRational` with no excluded points -/

/-- An `integral` answer of `integrateRational` is `rationalCert f roots` for some `roots`. -/
theorem integrateRational_eq_rationalCert {f : RatFn ℚ} {c : IntegralCert ℚ}
    (h : integrateRational f = .integral c) : ∃ roots, c = rationalCert f roots := by
  simp only [integrateRational, certify] at h
  split_ifs at h
  all_goals (simp only [RationalIntegral.integral.injEq] at h; exact ⟨_, h.symm⟩)

/-- `f = v′ + A/D`, with `A`, `D` coprime and every log argument dividing `D`. -/
theorem integrateRational_logPart {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) :
    f.toRatFunc = c.v.toRatFunc′ + ι (decompose f).2.2.1.toPoly / ι (decompose f).2.2.2.toPoly ∧
      IsCoprime (decompose f).2.2.1.toPoly (decompose f).2.2.2.toPoly ∧
      ∀ aG ∈ c.logs, aG.2.toPoly ∣ (decompose f).2.2.2.toPoly := by
  obtain ⟨roots, rfl⟩ := integrateRational_eq_rationalCert h
  obtain ⟨hf, -, hcop, -, -⟩ := decompose_spec f
  refine ⟨?_, hcop, ?_⟩
  · rw [deriv_rationalCert_v, hf, add_assoc]
  · intro aG haG
    simp only [rationalCert, List.mem_map] at haG
    obtain ⟨a, -, rfl⟩ := haG
    exact Risch.Poly.gcdMonic_dvd_left _ _

/-- A log argument of an `integral` answer has no zero (real or complex) where `f` has no pole. -/
theorem logArg_ne_zero {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) {t : ℂ}
    (ht : polyQ f.toRatFunc.denom t ≠ 0) {aG : ℚ × Risch.Poly ℚ} (haG : aG ∈ c.logs) :
    polyQ aG.2.toPoly t ≠ 0 := by
  obtain ⟨hid, hcop, hdvd⟩ := integrateRational_logPart h
  set A := (decompose f).2.2.1.toPoly
  set D := (decompose f).2.2.2.toPoly
  intro hG
  -- `D(t) = 0`
  have hD : polyQ D t = 0 := by
    obtain ⟨q, hq⟩ := hdvd aG haG
    simp only [polyQ] at hG ⊢
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hG, zero_mul]
  -- `A(t) ≠ 0`
  have hA : polyQ A t ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (fun p => polyQ p t) hab
    simp only [polyQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one] at this
    intro h0
    simp only [polyQ] at h0 hD
    rw [h0, hD, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  -- `A/D = f − v′` as germs at `t`, and the right side is analytic there
  have hfA : AnalyticAt ℂ (ratFnC f) t := (polyQ_analytic _ t).div (polyQ_analytic _ t) ht
  have hvA : AnalyticAt ℂ (ratFnC c.v) t := (polyQ_analytic _ t).div (polyQ_analytic _ t) (v_noPole f c h ht)
  have hgerm := congrArg (Φ t) hid
  rw [map_add, Φ_deriv, Φ_div, ← mk_ratFnC, ← mk_ratFnC, deriv_mk, φQ_eq, φQ_eq, div_eq_mul_inv,
    A6.mk_inv' (polyQ_analytic _ t).meromorphicAt, mk_mul, mk_add, mk_eq_mk] at hgerm
  -- on a punctured neighbourhood: `A = (f − v′)·D`
  have hev : polyQ A =ᶠ[𝓝[≠] t] fun z => (ratFnC f z - deriv (ratFnC c.v) z) * polyQ D z := by
    have hDne : ∀ᶠ z in 𝓝[≠] t, polyQ D z ≠ 0 := by
      rcases (polyQ_analytic D t).eventually_eq_zero_or_eventually_ne_zero with hz | hne
      · obtain ⟨-, -, -, hD0, -⟩ := decompose_spec f
        exact absurd (hz.filter_mono nhdsWithin_le_nhds) (polyQ_not_eventually_zero hD0 t)
      · exact hne
    filter_upwards [hgerm, hDne] with z hz hz0
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply] at hz
    rw [hz, add_sub_cancel_left, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hval := AC1.eq_of_punctured (polyQ_analytic A t).continuousAt
    ((hfA.sub hvA.deriv).mul (polyQ_analytic D t)).continuousAt hev
  simp only [Pi.mul_apply] at hval
  rw [hD, mul_zero] at hval
  exact hA hval

/-- **AC-2c.** `integrateRational`'s answer on a pole-free open interval: the log arguments have no zero there, and
`v + Σ aᵢ·log|Gᵢ|` is one antiderivative of `f` on the whole interval (up to one constant). -/
theorem integrateRational_real_all (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    (∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  have hne : ∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
    intro t ht aG haG h0
    have hpC : polyQ f.toRatFunc.denom t ≠ 0 := by rw [polyQ_ofReal]; exact_mod_cast hpole t ht
    exact logArg_ne_zero h hpC haG (by rw [polyQ_ofReal, h0]; simp)
  obtain ⟨-, F, hF, C, hC⟩ := integrateRational_real f c h J hJo hJc hpole
  refine ⟨hne, F, hF, C, fun t ht => hC t ⟨ht, ?_⟩⟩
  rintro ⟨-, aG, haG, h0⟩
  exact hne t ht aG haG h0

end Risch.Analytic.AC2

/-! ## AC-2a: the analytic layer -/

namespace Risch.Analytic.AC2

open Risch.Analytic.A6c

/-! ## Complex forms of A6c's crossing lemmas -/

/-- A function of a real variable with derivative `0` on an open set is locally constant there. -/
theorem const_nearC {G : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S) (hG : ∀ y ∈ S, HasDerivAt G 0 y)
    {t : ℝ} (ht : t ∈ S) : ∀ᶠ y in 𝓝 t, G y = G t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS t ht
  filter_upwards [Metric.ball_mem_nhds t hε] with y hy
  exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball t ε).isPreconnected
    (fun w hw => (hG w (hball hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hG w (hball hw)).deriv) hy (Metric.mem_ball_self hε)

theorem const_IooC {G : ℝ → ℂ} {a b : ℝ} (hG : ∀ y ∈ Set.Ioo a b, HasDerivAt G 0 y) {y w : ℝ}
    (hy : y ∈ Set.Ioo a b) (hw : w ∈ Set.Ioo a b) : G y = G w :=
  IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun u hu => (hG u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hG u hu).deriv) hy hw

/-- **Global assembly, complex form.** On an open preconnected `J`, if `F` is an antiderivative of `f` on `J` and
`R` one off a closed discrete `Z`, with one-sided limits at every point of `Z` differing by elements of `Λ`, then
`F − R` is locally constant on `J \ Z` and takes values in one coset of `Λ` there. -/
theorem cross_globalC {J Z : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {f F R : ℝ → ℂ}
    (hFd : ∀ t ∈ J, HasDerivAt F (f t) t) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (hR : ∀ t ∈ J \ Z, HasDerivAt R (f t) t) (Λ : AddSubgroup ℂ)
    (hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℂ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ Λ) :
    (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - R y = F t - R t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - R t₂) - (F t₁ - R t₁) ∈ Λ := by
  classical
  set G : ℝ → ℂ := fun t => F t - R t with hG
  have hG0 : ∀ t ∈ J \ Z, HasDerivAt G 0 t := fun t ht => by
    have := (hFd t ht.1).sub (hR t ht)
    rwa [sub_self] at this
  have hJZo : IsOpen (J \ Z) := open_diff hJo hZd
  refine ⟨fun t ht => const_nearC hJZo hG0 ht, ?_⟩
  choose! Lm Lp hLm hLp hΛ using hjump
  let p : J → ℂ ⧸ Λ := fun t => if (t : ℝ) ∈ Z then
    ((F t - Lp t : ℂ) : ℂ ⧸ Λ) else ((G t : ℂ) : ℂ ⧸ Λ)
  have hlc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t, htJ⟩
    suffices hs : ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ J, p ⟨y, hy⟩ = p ⟨t, htJ⟩ from
      (continuous_subtype_val.continuousAt.eventually hs).mono fun y hy => hy y.2
    by_cases htZ : t ∈ Z
    · obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
        ((eventually_nhdsWithin_iff.1 (hZd t htJ)).and (hJo.mem_nhds htJ))
      have hside : ∀ y, y ≠ t → dist y t < ε → y ∈ J \ Z := fun y hyt hd =>
        ⟨(hεP hd).2, (hεP hd).1 hyt⟩
      have hl : ∀ y ∈ Set.Ioo (t - ε) t, HasDerivAt G 0 y := fun y hy =>
        hG0 y (hside y hy.2.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      have hr : ∀ y ∈ Set.Ioo t (t + ε), HasDerivAt G 0 y := fun y hy =>
        hG0 y (hside y hy.1.ne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      have hFc : ContinuousAt F t := (hFd t htJ).continuousAt
      have hGl : ∀ y ∈ Set.Ioo (t - ε) t, G y = F t - Lm t := by
        intro y hy
        have h1 : Tendsto G (𝓝[<] t) (𝓝 (F t - Lm t)) :=
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLm t htJ htZ)
        have h2 : Tendsto G (𝓝[<] t) (𝓝 (G y)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show t - ε < t by linarith)] with w hw
          exact const_IooC hl hy hw
        exact tendsto_nhds_unique h2 h1
      have hGr : ∀ y ∈ Set.Ioo t (t + ε), G y = F t - Lp t := by
        intro y hy
        have h1 : Tendsto G (𝓝[>] t) (𝓝 (F t - Lp t)) :=
          (hFc.tendsto.mono_left nhdsWithin_le_nhds).sub (hLp t htJ htZ)
        have h2 : Tendsto G (𝓝[>] t) (𝓝 (G y)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with w hw
          exact const_IooC hr hy hw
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
    · filter_upwards [const_nearC hJZo hG0 ⟨htJ, htZ⟩, hJZo.mem_nhds ⟨htJ, htZ⟩] with y hy hyZ hyJ
      simp only [p, htZ, hyZ.2, ↓reduceIte, hy]
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJc
  intro t₁ ht₁ t₂ ht₂
  have h := hlc.apply_eq_of_preconnectedSpace ⟨t₁, ht₁.1⟩ ⟨t₂, ht₂.1⟩
  simp only [p, ht₁.2, ht₂.2, ↓reduceIte] at h
  have := QuotientAddGroup.eq.1 h
  convert this using 1
  simp only [hG]
  ring

/-- On a side interval where `exp ℓ = |r|·exp(iφ)·exp L`, a continuous `ℓ` is `log|r| + iφ + L + 2πik` for one
`k`. -/
theorem slot_log_side {a b φ : ℝ} {ℓ : ℝ → ℂ} {L : ℂ → ℂ} {r : ℝ → ℝ}
    (hL : ContinuousOn (fun t : ℝ => L t) (Set.Ioo a b)) (hℓ : ContinuousOn ℓ (Set.Ioo a b))
    (hU : ∀ t ∈ Set.Ioo a b,
      Complex.exp (ℓ t) = ((|r t| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * Complex.exp (L t))
    (hr : ∀ t ∈ Set.Ioo a b, r t ≠ 0) :
    ∃ k : ℤ, ∀ t ∈ Set.Ioo a b,
      ℓ t = (Real.log |r t| : ℂ) + φ * Complex.I + L t + k * (2 * Real.pi * Complex.I) := by
  set d : ℝ → ℂ := fun t => ℓ t - ((Real.log |r t| : ℂ) + φ * Complex.I + L t) with hd
  have hint : ∀ t ∈ Set.Ioo a b, ∃ n : ℤ, d t = n * (2 * Real.pi * Complex.I) := by
    intro t ht
    have hpos : 0 < |r t| := abs_pos.2 (hr t ht)
    refine Complex.exp_eq_one_iff.1 ?_
    rw [hd, Complex.exp_sub, hU t ht, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hpos]
    have : ((|r t| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * Complex.exp (L t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    exact div_self this
  have hre : ∀ t ∈ Set.Ioo a b, (d t).re = 0 := fun t ht => by
    obtain ⟨n, hn⟩ := hint t ht
    rw [hn]; simp
  have himint : ∀ t ∈ Set.Ioo a b, ∃ n : ℤ, (d t).im = n * (2 * Real.pi) := fun t ht => by
    obtain ⟨n, hn⟩ := hint t ht
    exact ⟨n, by rw [hn]; simp⟩
  have himc : ContinuousOn (fun t => (d t).im) (Set.Ioo a b) := by
    have : (fun t => (d t).im) = fun t => (ℓ t).im - φ - (L t).im := by
      funext t; simp [hd]; ring
    rw [this]
    exact ((Complex.continuous_im.comp_continuousOn hℓ).sub continuousOn_const).sub
      (Complex.continuous_im.comp_continuousOn hL)
  by_cases hne : (Set.Ioo a b).Nonempty
  · obtain ⟨t₁, ht₁⟩ := hne
    obtain ⟨k, hk⟩ := himint t₁ ht₁
    refine ⟨k, fun t ht => ?_⟩
    have h1 := Risch.Analytic.A6c.two_pi_const_Ioo himc himint ht ht₁
    have h2 : d t = k * (2 * Real.pi * Complex.I) := by
      apply Complex.ext
      · rw [hre t ht]; simp
      · rw [h1, hk]; simp
    rw [← h2, hd]; ring
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hne⟩

/-- **The crossing lemma, complex form.** Near a point `t₀` where the integrand is analytic, the complex form
`V + Σ cᵢ·ℓᵢ` with continuous logarithms `ℓᵢ` of `Uᵢ` chosen on each side has one-sided limits, differing by
`2πi·Σ kᵢ·cᵢ`, `kᵢ ∈ ℤ`. -/
theorem cross_complex {ι : Type*} (s : Finset ι) {t₀ : ℝ} {f Vc : ℂ → ℂ} {U : ι → ℂ → ℂ}
    (c : ι → ℂ) (hf : AnalyticAt ℂ f t₀) (hV : MeromorphicAt Vc t₀)
    (hU : ∀ i ∈ s, MeromorphicAt (U i) t₀ ∧ meromorphicOrderAt (U i) t₀ ≠ ⊤)
    (hid : f =ᶠ[𝓝[≠] (t₀ : ℂ)] fun z => deriv Vc z + ∑ i ∈ s, c i * logDeriv (U i) z)
    (V : ℝ → ℂ) (hVr : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = Vc t)
    (ℓ : ι → ℝ → ℂ) {a b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hℓl : ∀ i ∈ s, ContinuousOn (ℓ i) (Set.Ioo a t₀) ∧ ∀ t ∈ Set.Ioo a t₀, Complex.exp (ℓ i t) = U i t)
    (hℓr : ∀ i ∈ s, ContinuousOn (ℓ i) (Set.Ioo t₀ b) ∧ ∀ t ∈ Set.Ioo t₀ b, Complex.exp (ℓ i t) = U i t) :
    let R := fun t : ℝ => V t + ∑ i ∈ s, c i * ℓ i t
    ∃ Lm Lp : ℂ, Tendsto R (𝓝[<] t₀) (𝓝 Lm) ∧ Tendsto R (𝓝[>] t₀) (𝓝 Lp) ∧
      ∃ k : ι → ℤ, Lp - Lm = 2 * Real.pi * Complex.I * ∑ i ∈ s, (k i : ℂ) * c i := by
  intro R
  classical
  obtain ⟨hV0, hρ⟩ := cross_local s c hf hV hU hid
  obtain ⟨g, hg, hVg⟩ := hV.meromorphicOrderAt_nonneg_iff.1 hV0
  choose! L hL hfac using fun i hi => slot_factor (hU i hi).1 (hU i hi).2
  set m : ι → ℤ := fun i => ordZ (U i) t₀ with hm
  have hall : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = g t ∧ ∀ i ∈ s,
      U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧ AnalyticAt ℂ (L i) t := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] t₀, V t = g t := by
      filter_upwards [hVr, ev_real_punct hVg] with t h1 h2 using h1.trans h2
    have h2 : ∀ᶠ t : ℝ in 𝓝[≠] t₀, ∀ i ∈ s,
        U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧ AnalyticAt ℂ (L i) t :=
      (Filter.eventually_all_finset s).2 fun i hi => by
        filter_upwards [ev_real_punct (hfac i hi),
          nhdsWithin_le_nhds (Risch.Analytic.A6b.ev_real (hL i hi).eventually_analyticAt)]
          with t h2 h4 using ⟨h2, h4⟩
    exact h1.and h2
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hall)
  set δ' := min δ (min (t₀ - a) (b - t₀)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (lt_min (by linarith) (by linarith))
  have hP : ∀ t : ℝ, t ≠ t₀ → |t - t₀| < δ' → V t = g t ∧ ∀ i ∈ s,
      U i t = ((t : ℂ) - t₀) ^ (m i) * Complex.exp (L i t) ∧ AnalyticAt ℂ (L i) t := fun t ht hd =>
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
  have hLcI : ∀ i ∈ s, ∀ I : Set ℝ, (∀ t ∈ I, t ≠ t₀ ∧ |t - t₀| < δ') →
      ContinuousOn (fun t : ℝ => L i t) I := by
    intro i hi I hI t ht
    have ha := ((hP t (hI t ht).1 (hI t ht).2).2 i hi).2
    exact (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  set C : ℝ → ℂ := fun t => g t + ∑ i ∈ s, c i * L i t with hCdef
  have hLc : ∀ i ∈ s, ContinuousAt (fun t : ℝ => L i t) t₀ := fun i hi =>
    (hL i hi).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hCc : ContinuousAt C t₀ := by
    refine (hg.continuousAt.comp Complex.continuous_ofReal.continuousAt).add ?_
    exact tendsto_finsetSum s fun i hi => continuousAt_const.mul (hLc i hi)
  have hkr : ∀ i ∈ s, ∃ k : ℤ, ∀ t ∈ Ir,
      ℓ i t = (Real.log |(t - t₀) ^ (m i)| : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + L i t +
        k * (2 * Real.pi * Complex.I) := by
    intro i hi
    exact slot_log_side (hLcI i hi Ir hIr) ((hℓr i hi).1.mono hIrb)
      (fun t ht => by
        obtain ⟨-, h2⟩ := hP t (hIr t ht).1 (hIr t ht).2
        rw [(hℓr i hi).2 t (hIrb ht), (h2 i hi).1, side_factor_right ht.1])
      (fun t ht => zpow_ne_zero _ (sub_ne_zero.2 (hIr t ht).1))
  have hkl : ∀ i ∈ s, ∃ k : ℤ, ∀ t ∈ Il,
      ℓ i t = (Real.log |(t - t₀) ^ (m i)| : ℂ) + (((m i : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I + L i t +
        k * (2 * Real.pi * Complex.I) := by
    intro i hi
    exact slot_log_side (hLcI i hi Il hIl) ((hℓl i hi).1.mono hIla)
      (fun t ht => by
        obtain ⟨-, h2⟩ := hP t (hIl t ht).1 (hIl t ht).2
        rw [(hℓl i hi).2 t (hIla ht), (h2 i hi).1, side_factor_left ht.2])
      (fun t ht => zpow_ne_zero _ (sub_ne_zero.2 (hIl t ht).1))
  choose! kp hkp using hkr
  choose! km hkm using hkl
  have hlogm : ∀ i (t : ℝ), (Real.log |(t - t₀) ^ (m i)| : ℂ) = (m i : ℂ) * (Real.log |t - t₀| : ℂ) := by
    intro i t
    rw [abs_zpow, Real.log_zpow]; push_cast; ring
  have hρ' : ∑ i ∈ s, c i * (m i : ℂ) = 0 := hρ
  have hRr : ∀ t ∈ Ir, R t = C t + 2 * Real.pi * Complex.I * ∑ i ∈ s, (kp i : ℂ) * c i := by
    intro t ht
    obtain ⟨hv, -⟩ := hP t (hIr t ht).1 (hIr t ht).2
    have hterm : ∀ i ∈ s, c i * ℓ i t = c i * L i t + (c i * (m i : ℂ)) * (Real.log |t - t₀| : ℂ) +
        2 * Real.pi * Complex.I * ((kp i : ℂ) * c i) := by
      intro i hi
      rw [hkp i hi t ht, hlogm]; push_cast; ring
    simp only [R, hCdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hρ', hv]
    ring
  have hRl : ∀ t ∈ Il, R t = C t + 2 * Real.pi * Complex.I * ∑ i ∈ s, (km i : ℂ) * c i := by
    intro t ht
    obtain ⟨hv, -⟩ := hP t (hIl t ht).1 (hIl t ht).2
    have hterm : ∀ i ∈ s, c i * ℓ i t = c i * L i t + (c i * (m i : ℂ)) * (Real.log |t - t₀| : ℂ) +
        (c i * (m i : ℂ)) * (Real.pi * Complex.I) + 2 * Real.pi * Complex.I * ((km i : ℂ) * c i) := by
      intro i hi
      rw [hkm i hi t ht, hlogm]; push_cast; ring
    simp only [R, hCdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hρ', hv]
    ring
  have hCt : Tendsto C (𝓝 t₀) (𝓝 (C t₀)) := hCc.tendsto
  refine ⟨C t₀ + 2 * Real.pi * Complex.I * ∑ i ∈ s, (km i : ℂ) * c i,
    C t₀ + 2 * Real.pi * Complex.I * ∑ i ∈ s, (kp i : ℂ) * c i, ?_, ?_, fun i => kp i - km i, ?_⟩
  · refine ((hCt.mono_left nhdsWithin_le_nhds).add_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show t₀ - δ' < t₀ by linarith)] with t ht
    exact (hRl t ht).symm
  · refine ((hCt.mono_left nhdsWithin_le_nhds).add_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + δ' by linarith)] with t ht
    exact (hRr t ht).symm
  · have : ∑ i ∈ s, (((kp i - km i : ℤ)) : ℂ) * c i =
        ∑ i ∈ s, (kp i : ℂ) * c i - ∑ i ∈ s, (km i : ℂ) * c i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [this]
    ring

/-- A continuous logarithm of an analytic nonvanishing `U` has derivative `U′/U`. -/
theorem contLog_hasDerivAt {U : ℂ → ℂ} {ℓ : ℝ → ℂ} {t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hU : AnalyticAt ℂ U t) (hU0 : U t ≠ 0) (hℓc : ContinuousOn ℓ S)
    (hℓ : ∀ s ∈ S, Complex.exp (ℓ s) = U s) :
    HasDerivAt ℓ (deriv U t / U t) t := by
  set W : ℝ → ℂ := fun s => U s / U t with hW
  have hWd : HasDerivAt W (deriv U t / U t) t :=
    (hU.differentiableAt.hasDerivAt.comp_ofReal).div_const _
  have hWt : W t = 1 := div_self hU0
  have hWs : ∀ᶠ s in 𝓝 t, W s ∈ Complex.slitPlane := by
    have : W t ∈ Complex.slitPlane := by rw [hWt]; exact Complex.one_mem_slitPlane
    exact hWd.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds this)
  set Lg : ℝ → ℂ := fun s => ℓ t + Complex.log (W s) with hLg
  have hLd : HasDerivAt Lg (deriv U t / U t) t := by
    have := (hWd.clog_real (by rw [hWt]; exact Complex.one_mem_slitPlane)).const_add (ℓ t)
    rwa [hWt, div_one] at this
  -- `ℓ = Lg` near `t`
  set d : ℝ → ℂ := fun s => ℓ s - Lg s with hd
  have hdint : ∀ᶠ s in 𝓝 t, ∃ n : ℤ, d s = n * (2 * Real.pi * Complex.I) := by
    filter_upwards [hS, hWs] with s hs hws
    refine Complex.exp_eq_one_iff.1 ?_
    have hW0 : W s ≠ 0 := Complex.slitPlane_ne_zero hws
    have hUs : U s = W s * U t := by rw [hW]; field_simp
    rw [hd, Complex.exp_sub, hLg, Complex.exp_add, Complex.exp_log hW0, hℓ s hs, hℓ t (mem_of_mem_nhds hS),
      hUs]
    field_simp
  have hdc : ContinuousAt (fun s => (d s).im) t :=
    Complex.continuous_im.continuousAt.comp
      ((hℓc.continuousAt hS).sub hLd.continuousAt)
  have himint : ∀ᶠ s in 𝓝 t, ∃ n : ℤ, (d s).im = n * (2 * Real.pi) := by
    filter_upwards [hdint] with s ⟨n, hn⟩
    exact ⟨n, by rw [hn]; simp⟩
  have hdt : d t = 0 := by simp [hd, hLg, hWt]
  have hev : ∀ᶠ s in 𝓝 t, d s = 0 := by
    filter_upwards [Risch.Analytic.A6b.eventually_eq_of_two_pi hdc himint, hdint] with s h1 ⟨n, hn⟩
    rw [hdt, Complex.zero_im] at h1
    apply Complex.ext
    · rw [hn]; simp
    · rw [h1]; simp
  refine hLd.congr_of_eventuallyEq ?_
  filter_upwards [hev] with s hs
  exact (sub_eq_zero.1 hs)

end Risch.Analytic.AC2

/-! ## AC-2a: definitions (signed off, ADR 0068 §10.7) -/

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCInt Risch.Analytic.A8 Risch.Analytic.A6c

/-- **D-YJ.** `c·exp(log(T(z)/T(a))/n)`: a branch of `yⁿ = T` near every real point where `T(z)/T(a)` is in the slit
plane (in particular on any interval through `a` free of real zeros of `T`, when `cⁿ = T(a)`). -/
def branchFn (T : PQ) (n : ℕ) (a : ℝ) (c : ℂ) (z : ℂ) : ℂ :=
  c * Complex.exp (Complex.log (polyFn T z / polyFn T a) / n)

/-- **D-EF.** A polynomial in `x` with coefficients in `ℚ[z]`, at `z = ρ`, as a function (`AlgReal.kx`). -/
def kxFn (ρ : ℂ) (a : List PQ) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range a.length, Risch.AlgC.cval ρ (a.getD j 0) * t ^ j

/-- **D-EF.** An `AElt` at `z = ρ` along `Y` (`AlgReal.eval`). -/
def evalFn (ρ : ℂ) (e : AElt) (Y : ℂ → ℂ) (t : ℂ) : ℂ :=
  (∑ i ∈ Finset.range e.num.length, kxFn ρ (e.num.getD i []) t * Y t ^ i) / kxFn ρ e.den t

/-- **D-EF.** The integrand `(Σ numᵢ(x) yⁱ)/den(x)` along `Y` (`AlgReal.gVal`). -/
def gFn (inp : AlgInput) (Y : ℂ → ℂ) (t : ℂ) : ℂ :=
  (∑ i ∈ Finset.range inp.num.length, polyFn (inp.num.getD i 0) t * Y t ^ i) / polyFn inp.den t

/-- **D-CL.** Continuous logarithms along `J \ Z` of an answer's log arguments, read along `Y`. -/
def ContLogAlg (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) :
    Prop :=
  ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
    ContinuousOn (ℓ b ρ cu) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ b ρ cu t) = evalFn ρ cu.2 Y t

/-- **D-AF.** The answer's antiderivative along `J`: `v(t, Y(t)) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u) ∈ b} c(ρ)·ℓ(t)`. -/
def algAntiFn (a : AlgAntider2) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) (t : ℝ) : ℂ :=
  evalFn 0 a.v Y t + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
    (b.2.map fun cu => Risch.AlgC.cval ρ cu.1 * ℓ b ρ cu t).sum).sum

/-- **D-ZA.** The excluded set: points of `J` where a log argument or a denominator of the answer vanishes. -/
def exclAlg (a : AlgAntider2) (Y : ℂ → ℂ) (J : Set ℝ) : Set ℝ :=
  {t ∈ J | kxFn 0 a.v.den t = 0 ∨ ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
    kxFn ρ cu.2.den t = 0 ∨ evalFn ρ cu.2 Y t = 0}

/-- **D-ΛA.** The jump lattice: `2πi·Σ ℤ·c(ρ)`. -/
def algJumpLattice (a : AlgAntider2) : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
    w = 2 * Real.pi * Complex.I * Risch.AlgC.cval ρ cu.1}

/-! ## Sanity tests of the definitions -/

/-- D-ΛA is not everything: with no blocks the lattice is `0` (so jumps are claimed only where logs exist). -/
theorem algJumpLattice_nil (v : AElt) : algJumpLattice ⟨v, []⟩ = ⊥ := by
  rw [algJumpLattice, AddSubgroup.closure_eq_bot_iff]
  rintro w ⟨b, hb, -⟩
  simp at hb

/-- D-AF with no blocks is `v` along `Y`. -/
theorem algAntiFn_nil (v : AElt) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) (t : ℝ) :
    algAntiFn ⟨v, []⟩ Y ℓ t = evalFn 0 v Y t := by
  simp [algAntiFn]

/-! ## The flat list of log terms -/

/-- A log term: its block, root and `(c, u)`. -/
abbrev Trip := (PQ × List (PQ × AElt)) × ℂ × (PQ × AElt)

/-- The answer's log terms as one list. -/
def flat (a : AlgAntider2) : List Trip :=
  a.blocks.flatMap fun b => (rootsZ ℂ b.1).toList.flatMap fun ρ => b.2.map fun cu => (b, ρ, cu)

theorem mem_flat {a : AlgAntider2} {p : Trip} :
    p ∈ flat a ↔ p.1 ∈ a.blocks ∧ p.2.1 ∈ rootsZ ℂ p.1.1 ∧ p.2.2 ∈ p.1.2 := by
  obtain ⟨b, ρ, cu⟩ := p
  simp only [flat, List.mem_flatMap, Finset.mem_toList, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', ρ', hρ', cu', hcu', rfl, rfl, rfl⟩
    exact ⟨hb', hρ', hcu'⟩
  · rintro ⟨hb, hρ, hcu⟩
    exact ⟨b, hb, ρ, hρ, cu, hcu, rfl, rfl, rfl⟩

theorem sum_flatMap' {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]; rfl

theorem nested_flat {β : Type*} [AddCommMonoid β] (a : AlgAntider2) (h : Trip → β) :
    (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1, (b.2.map fun cu => h (b, ρ, cu)).sum).sum =
      ((flat a).map h).sum := by
  simp only [flat, List.map_flatMap, sum_flatMap', List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [← Finset.sum_map_toList (rootsZ ℂ b.1) (fun ρ => (List.map (fun cu => h (b, ρ, cu)) b.2).sum)]
  simp [Function.comp_def]

/-! ## The branch along an interval -/

theorem polyFn_real (T : PQ) (t : ℝ) :
    polyFn T t = ((((CompPoly.CPolynomial.toPoly T).map (algebraMap ℚ ℝ)).eval t : ℝ) : ℂ) := by
  have h : algebraMap ℚ ℂ = Complex.ofRealHom.comp (algebraMap ℚ ℝ) := RingHom.ext_rat _ _
  rw [polyFn, h, ← Polynomial.map_map, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

/-- On a preconnected `J` free of real zeros of `T`, `T(t)/T(t₀)` is a positive real. -/
theorem polyFn_ratio_pos {T : PQ} {J : Set ℝ} (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    0 < ((CompPoly.CPolynomial.toPoly T).map (algebraMap ℚ ℝ)).eval t /
      ((CompPoly.CPolynomial.toPoly T).map (algebraMap ℚ ℝ)).eval t₀ := by
  set p := (CompPoly.CPolynomial.toPoly T).map (algebraMap ℚ ℝ)
  have hp : ∀ s ∈ J, p.eval s ≠ 0 := fun s hs h0 => hTJ s hs (by rw [polyFn_real, h0]; simp)
  have hc : ContinuousOn (fun s => p.eval s) J := p.continuous.continuousOn
  rcases lt_or_gt_of_ne (hp t ht) with h1 | h1 <;> rcases lt_or_gt_of_ne (hp t₀ ht₀) with h2 | h2
  · exact div_pos_of_neg_of_neg h1 h2
  · obtain ⟨s, hs, hs0⟩ := hJc.intermediate_value ht ht₀ hc ⟨h1.le, h2.le⟩
    exact absurd hs0 (hp s hs)
  · obtain ⟨s, hs, hs0⟩ := hJc.intermediate_value ht₀ ht hc ⟨h2.le, h1.le⟩
    exact absurd hs0 (hp s hs)
  · exact div_pos h1 h2

theorem ratio_slit {T : PQ} {J : Set ℝ} (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    polyFn T t / polyFn T t₀ ∈ Complex.slitPlane := by
  rw [polyFn_real, polyFn_real, ← Complex.ofReal_div]
  exact Complex.ofReal_mem_slitPlane.2 (polyFn_ratio_pos hJc hTJ ht ht₀)

theorem branchFn_analytic {T : PQ} {J : Set ℝ} (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (n : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) {t : ℝ} (ht : t ∈ J) :
    AnalyticAt ℂ (branchFn T n t₀ c) (t : ℂ) :=
  analyticAt_const.mul ((((polyFn_analytic T _).div_const).clog (ratio_slit hJc hTJ ht ht₀)).div_const.cexp)

/-- At every point of `J`, `branchFn` is a branch of `yⁿ = T`. -/
theorem branchFn_branch {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) {J : Set ℝ}
    (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ)
    (hc : c ^ inp.C.n = polyFn T t₀) {t : ℝ} (ht : t ∈ J) :
    CurveBranch (t : ℂ) inp (mk (t : ℂ) _ (branchFn_analytic hJc hTJ inp.C.n ht₀ c ht).meromorphicAt) := by
  have hn : 2 ≤ inp.C.n := Risch.G5.two_le_n_of_superF hT
  have hn0 : (inp.C.n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hT0 : polyFn T t₀ ≠ 0 := hTJ t₀ ht₀
  rw [CurveBranch, curveEval_superF (t : ℂ) hT, mk_pow, sub_eq_zero, mk_eq_mk]
  filter_upwards [((polyFn_analytic T (t : ℂ)).continuousAt.eventually_ne (hTJ t ht)).filter_mono
    nhdsWithin_le_nhds] with z hz
  simp only [Pi.pow_apply, branchFn, mul_pow, ← Complex.exp_nat_mul]
  rw [mul_div_cancel₀ _ hn0, Complex.exp_log (div_ne_zero hz hT0), hc]
  field_simp

/-! ## The germ reading of the answer's elements along a branch function -/

theorem kxFn_analytic (ρ : ℂ) (a : List PQ) (z : ℂ) : AnalyticAt ℂ (kxFn ρ a) z := by
  unfold kxFn
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow j)

theorem evalFn_mero (ρ : ℂ) (e : AElt) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z) :
    MeromorphicAt (evalFn ρ e Y) z := by
  unfold evalFn
  exact (Finset.analyticAt_fun_sum _ fun i _ => (kxFn_analytic ρ _ z).mul (hY.pow i)).meromorphicAt.div
    (kxFn_analytic ρ _ z).meromorphicAt

theorem evalFn_analytic (ρ : ℂ) (e : AElt) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (h0 : kxFn ρ e.den z ≠ 0) : AnalyticAt ℂ (evalFn ρ e Y) z := by
  unfold evalFn
  exact (Finset.analyticAt_fun_sum _ fun i _ => (kxFn_analytic ρ _ z).mul (hY.pow i)).div
    (kxFn_analytic ρ _ z) h0

theorem gFn_analytic (inp : AlgInput) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z) (h0 : polyFn inp.den z ≠ 0) :
    AnalyticAt ℂ (gFn inp Y) z := by
  unfold gFn
  exact (Finset.analyticAt_fun_sum _ fun i _ => (polyFn_analytic _ z).mul (hY.pow i)).div
    (polyFn_analytic _ z) h0

theorem gFn_mero (inp : AlgInput) {Y : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z) : MeromorphicAt (gFn inp Y) z := by
  unfold gFn
  exact (Finset.analyticAt_fun_sum _ fun i _ => (polyFn_analytic _ z).mul (hY.pow i)).meromorphicAt.div
    (polyFn_analytic _ z).meromorphicAt

section Reading

variable {z : ℂ} {inp : AlgInput} {Yf : ℂ → ℂ} (hYf : AnalyticAt ℂ Yf z)
  (hY : CurveBranch z inp (mk z Yf hYf.meromorphicAt))
include hY

theorem germ_kx (ρ : ℂ) (a : List PQ) :
    letI := branchDiff z hY
    (branchField z _).val ((germReal z inp _ hY).kx ρ a) =
      mk z (kxFn ρ a) (kxFn_analytic ρ a z).meromorphicAt := by
  letI := branchDiff z hY
  unfold AlgReal.kx
  rw [map_sum]
  have e : ∀ j ∈ Finset.range a.length, (branchField z (mk z Yf hYf.meromorphicAt)).val
      (algebraMap ℂ _ (Risch.AlgC.cval ρ (a.getD j 0)) * (germReal z inp _ hY).x ^ j) =
      mk z (fun w => Risch.AlgC.cval ρ (a.getD j 0) * w ^ j)
        (analyticAt_const.mul (analyticAt_id.pow j)).meromorphicAt := fun j _ => by
    rw [map_mul, map_pow, AlgHom.commutes]; rfl
  rw [Finset.sum_congr rfl e, mk_sum_mero]
  exact (mk_eq_mk _ _ _).2 (Filter.Eventually.of_forall fun w => by simp [kxFn])

theorem germ_eval (ρ : ℂ) (e : AElt) :
    letI := branchDiff z hY
    (branchField z _).val ((germReal z inp _ hY).eval ρ e) = mk z (evalFn ρ e Yf) (evalFn_mero ρ e hYf) := by
  letI := branchDiff z hY
  unfold AlgReal.eval
  rw [map_div₀, map_sum]
  have e1 : ∀ i ∈ Finset.range e.num.length, (branchField z (mk z Yf hYf.meromorphicAt)).val
      ((germReal z inp _ hY).kx ρ (e.num.getD i []) * (germReal z inp _ hY).y ^ i) =
      mk z (fun t => kxFn ρ (e.num.getD i []) t * Yf t ^ i)
        ((kxFn_analytic ρ _ z).mul (hYf.pow i)).meromorphicAt := fun i _ => by
    rw [map_mul, map_pow, germ_kx hYf hY]; rfl
  rw [Finset.sum_congr rfl e1, mk_sum_mero, germ_kx hYf hY, div_eq_mul_inv,
    A6.mk_inv' (kxFn_analytic ρ _ z).meromorphicAt, mk_mul]
  exact (mk_eq_mk _ _ _).2 (Filter.Eventually.of_forall fun t => by simp [evalFn, div_eq_mul_inv])

theorem germ_vx (p : PQ) :
    letI := branchDiff z hY
    (branchField z _).val ((germReal z inp _ hY).vx p) = mk z (polyFn p) (polyFn_analytic p z).meromorphicAt := by
  letI := branchDiff z hY
  rw [mk_polyFn]
  unfold AlgReal.vx
  have h := Polynomial.hom_eval₂ (CompPoly.CPolynomial.toPoly p) (algebraMap ℚ (branchField z (mk z Yf hYf.meromorphicAt)))
    ((branchField z (mk z Yf hYf.meromorphicAt)).val : _ →+* M z) (germReal z inp _ hY).x
  refine h.trans ?_
  congr 1

theorem germ_gVal :
    letI := branchDiff z hY
    (branchField z _).val (germReal z inp _ hY).gVal =
      mk z (gFn inp Yf) (gFn_mero inp hYf) := by
  letI := branchDiff z hY
  unfold AlgReal.gVal
  rw [map_div₀, map_sum]
  have e1 : ∀ i ∈ Finset.range inp.num.length, (branchField z (mk z Yf hYf.meromorphicAt)).val
      ((germReal z inp _ hY).vx (inp.num.getD i 0) * (germReal z inp _ hY).y ^ i) =
      mk z (fun t => polyFn (inp.num.getD i 0) t * Yf t ^ i)
        ((polyFn_analytic _ z).mul (hYf.pow i)).meromorphicAt := fun i _ => by
    rw [map_mul, map_pow, germ_vx hYf hY]; rfl
  rw [Finset.sum_congr rfl e1, mk_sum_mero, germ_vx hYf hY, div_eq_mul_inv,
    A6.mk_inv' (polyFn_analytic _ z).meromorphicAt, mk_mul]
  exact (mk_eq_mk _ _ _).2 (Filter.Eventually.of_forall fun t => by simp [gFn, div_eq_mul_inv])

end Reading

end Risch.Analytic.AC2

/-! ## The answer's identity as functions -/

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCInt Risch.Analytic.A8 Risch.Analytic.A6c

/-- A log term's coefficient `c(ρ)`. -/
def coefF (p : Trip) : ℂ := Risch.AlgC.cval p.2.1 p.2.2.1

/-- A log term's argument `u(ρ)` along `Y`. -/
def argF (Y : ℂ → ℂ) (p : Trip) : ℂ → ℂ := evalFn p.2.1 p.2.2.2 Y

/-- A nonzero germ's function is nonzero on a punctured neighbourhood. -/
theorem ev_ne_of_mk_ne {z : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f z) (h : mk z f hf ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((mk_eq_mk z _ (MeromorphicAt.const 0 z)).2 h0) h
  · exact h0

theorem ord_ne_top_of_mk_ne {z : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f z) (h : mk z f hf ≠ 0) :
    meromorphicOrderAt f z ≠ ⊤ := fun htop =>
  h ((mk_eq_mk z _ (MeromorphicAt.const 0 z)).2 (meromorphicOrderAt_eq_top_iff.1 htop))

section Reading

variable {z : ℂ} {inp : AlgInput} {Yf : ℂ → ℂ} (hYf : AnalyticAt ℂ Yf z)
  (hY : CurveBranch z inp (mk z Yf hYf.meromorphicAt))
include hY

/-- **An `integral` answer at the realization `ℂ(z, Y)`, read as functions:** the denominators and log arguments
are nonzero germs, and `g = V′ + Σ cᵢ·logDeriv Uᵢ` on a punctured neighbourhood of `z`. -/
theorem holds_fun (a : AlgAntider2)
    (hH : letI := branchDiff z hY; (AlgResult2.integral a).Holds (germReal z inp _ hY)) :
    mk z (kxFn 0 a.v.den) (kxFn_analytic 0 _ z).meromorphicAt ≠ 0 ∧
    (∀ p ∈ flat a, mk z (kxFn p.2.1 p.2.2.2.den) (kxFn_analytic _ _ z).meromorphicAt ≠ 0 ∧
      mk z (argF Yf p) (evalFn_mero _ _ hYf) ≠ 0) ∧
    gFn inp Yf =ᶠ[𝓝[≠] z] fun w => deriv (evalFn 0 a.v Yf) w +
      ∑ i : Fin (flat a).length, coefF ((flat a).get i) * logDeriv (argF Yf ((flat a).get i)) w := by
  letI := branchDiff z hY
  obtain ⟨-, hv0, hlog, hg⟩ := hH
  set φ := (branchField z (mk z Yf hYf.meromorphicAt)).val
  have hcoe : ∀ w : branchField z (mk z Yf hYf.meromorphicAt), w ≠ 0 → φ w ≠ 0 := fun w hw h0 =>
    hw (Subtype.ext h0)
  refine ⟨?_, fun p hp => ?_, ?_⟩
  · rw [← germ_kx hYf hY]; exact hcoe _ hv0
  · obtain ⟨hb, hρ, hcu⟩ := mem_flat.1 hp
    obtain ⟨h1, h2⟩ := hlog p.1 hb p.2.1 hρ p.2.2 hcu
    refine ⟨by rw [← germ_kx hYf hY]; exact hcoe _ h1, ?_⟩
    show mk z (evalFn p.2.1 p.2.2.2 Yf) (evalFn_mero _ _ hYf) ≠ 0
    rw [← germ_eval hYf hY]; exact hcoe _ h2
  · have hg' := congrArg φ hg
    have hd : ∀ w : branchField z (mk z Yf hYf.meromorphicAt), φ (w′) = (φ w)′ := fun w => rfl
    rw [map_add, hd, germ_gVal hYf hY, germ_eval hYf hY, deriv_mk, map_list_sum, List.map_map] at hg'
    have hblk : ∀ b ∈ a.blocks, (φ ∘ blockVal (germReal z inp _ hY)) b =
        ∑ ρ ∈ rootsZ ℂ b.1, (b.2.map fun cu => mk z (fun w => coefF (b, ρ, cu) * logDeriv (argF Yf (b, ρ, cu)) w)
          ((MeromorphicAt.const _ z).mul (evalFn_mero _ _ hYf).logDeriv)).sum := by
      intro b _
      rw [Function.comp_apply, blockVal, map_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun cu _ => ?_
      rw [Function.comp_apply, map_div₀, map_mul, AlgHom.commutes, hd, germ_eval hYf hY, mul_div_assoc,
        ← Differential.logDeriv, logDeriv_mk]
      rfl
    rw [List.map_congr_left hblk, nested_flat a (fun p => mk z (fun w => coefF p * logDeriv (argF Yf p) w)
      ((MeromorphicAt.const _ z).mul (evalFn_mero _ _ hYf).logDeriv)), AC1.list_sum_fin, mk_sum_mero, mk_add] at hg'
    exact (mk_eq_mk _ _ _).1 hg'

end Reading

/-- Outside the excluded set, every denominator and log argument is nonzero. -/
theorem not_excl {a : AlgAntider2} {Y : ℂ → ℂ} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (htZ : t ∉ exclAlg a Y J) :
    kxFn 0 a.v.den t ≠ 0 ∧ ∀ p ∈ flat a, kxFn p.2.1 p.2.2.2.den t ≠ 0 ∧ argF Y p t ≠ 0 := by
  refine ⟨fun h0 => htZ ⟨ht, Or.inl h0⟩, fun p hp => ?_⟩
  obtain ⟨hb, hρ, hcu⟩ := mem_flat.1 hp
  exact ⟨fun h0 => htZ ⟨ht, Or.inr ⟨p.1, hb, p.2.1, hρ, p.2.2, hcu, Or.inl h0⟩⟩,
    fun h0 => htZ ⟨ht, Or.inr ⟨p.1, hb, p.2.1, hρ, p.2.2, hcu, Or.inr h0⟩⟩⟩

theorem algAntiFn_flat (a : AlgAntider2) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (t : ℝ) : algAntiFn a Y ℓ t = evalFn 0 a.v Y t +
      ∑ i : Fin (flat a).length, coefF ((flat a).get i) * ℓ ((flat a).get i).1 ((flat a).get i).2.1
        ((flat a).get i).2.2 t := by
  rw [algAntiFn]
  congr 1
  exact (nested_flat a (fun p : Trip => coefF p * ℓ p.1 p.2.1 p.2.2 t)).trans (AC1.list_sum_fin _ _)

theorem mem_algJumpLattice {a : AlgAntider2} (k : Fin (flat a).length → ℤ) :
    2 * Real.pi * Complex.I * ∑ i : Fin (flat a).length, (k i : ℂ) * coefF ((flat a).get i) ∈
      algJumpLattice a := by
  rw [Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨hb, hρ, hcu⟩ := mem_flat.1 (List.get_mem (flat a) i)
  have hgen : 2 * Real.pi * Complex.I * coefF ((flat a).get i) ∈ algJumpLattice a :=
    AddSubgroup.subset_closure ⟨_, hb, _, hρ, _, hcu, rfl⟩
  have := AddSubgroup.zsmul_mem _ hgen (k i)
  rw [zsmul_eq_mul] at this
  convert this using 1
  ring

/-! ## AC-2a -/

/-- **AC-2a core (proof refactor, ADR 0068 §15.3).** AC-2a-S's argument for any `Y` analytic at every point of `J`
whose germ at every point of `J` is a branch, with a base point `t₀ ∈ J` for the FTC. -/
theorem algAnti_core {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {Y : ℂ → ℂ} (hYA : ∀ t ∈ J, AnalyticAt ℂ Y (t : ℂ))
    (hYB : ∀ t (ht : t ∈ J), CurveBranch (t : ℂ) inp (mk (t : ℂ) Y (hYA t ht).meromorphicAt))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  classical
  intro Z
  have hF : ∀ t (ht : t ∈ J), _ := fun t ht =>
    letI := branchDiff (t : ℂ) (hYB t ht)
    holds_fun (hYA t ht) (hYB t ht) a (h ℂ _ (germReal (t : ℂ) inp _ (hYB t ht)))
  set n := (flat a).length
  -- `Z` is closed and discrete in `J`
  have hZd : ∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z := by
    intro x hx
    obtain ⟨hv0, hlog, -⟩ := hF x hx
    have h1 := ev_ne_of_mk_ne _ hv0
    have h2 : ∀ᶠ w in 𝓝[≠] (x : ℂ), ∀ p ∈ (flat a).toFinset, kxFn p.2.1 p.2.2.2.den w ≠ 0 ∧ argF Y p w ≠ 0 :=
      (Filter.eventually_all_finset _).2 fun p hp =>
        (ev_ne_of_mk_ne _ (hlog p (List.mem_toFinset.1 hp)).1).and
          (ev_ne_of_mk_ne _ (hlog p (List.mem_toFinset.1 hp)).2)
    filter_upwards [ev_real_punct (h1.and h2)] with s ⟨hs1, hs2⟩ hsZ
    obtain ⟨-, h0⟩ := hsZ
    rcases h0 with h0 | ⟨b, hb, ρ, hρ, cu, hcu, h0⟩
    · exact hs1 h0
    · have hp : ((b, ρ, cu) : Trip) ∈ flat a := mem_flat.2 ⟨hb, hρ, hcu⟩
      obtain ⟨e1, e2⟩ := hs2 _ (List.mem_toFinset.2 hp)
      rcases h0 with h0 | h0
      · exact e1 h0
      · exact e2 h0
  refine ⟨hZd, ?_⟩
  -- the antiderivative, by the FTC
  have hgA : ∀ t ∈ J, AnalyticAt ℂ (gFn inp Y) (t : ℂ) := fun t ht => gFn_analytic inp (hYA t ht) (hdenJ t ht)
  have hgc : ContinuousOn (fun t : ℝ => gFn inp Y t) J := fun t ht =>
    ((hgA t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hoc : J.OrdConnected := hJc.ordConnected
  set F : ℝ → ℂ := fun u => ∫ x in t₀..u, gFn inp Y x with hFdef
  have hFd : ∀ t ∈ J, HasDerivAt F (gFn inp Y t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hgc.mono (hoc.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hgc.stronglyMeasurableAtFilter hJo t ht) (hgc.continuousAt (hJo.mem_nhds ht))
  refine ⟨F, hFd, fun ℓ hℓ => ?_⟩
  set ℓF : Trip → ℝ → ℂ := fun p => ℓ p.1 p.2.1 p.2.2
  have hℓF : ∀ p ∈ flat a, ContinuousOn (ℓF p) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓF p t) = argF Y p t :=
    fun p hp => by
      obtain ⟨hb, hρ, hcu⟩ := mem_flat.1 hp
      exact hℓ p.1 hb p.2.1 hρ p.2.2 hcu
  have hR : ∀ t, algAntiFn a Y ℓ t = evalFn 0 a.v Y t + ∑ i : Fin n, coefF ((flat a).get i) * ℓF ((flat a).get i) t :=
    algAntiFn_flat a Y ℓ
  have hS : IsOpen (J \ Z) := open_diff hJo hZd
  -- `algAntiFn` is an antiderivative off `Z`
  have hRd : ∀ t ∈ J \ Z, HasDerivAt (algAntiFn a Y ℓ) (gFn inp Y t) t := by
    rintro t ⟨htJ, htZ⟩
    obtain ⟨hv0, hlog⟩ := not_excl htJ htZ
    obtain ⟨-, -, hid⟩ := hF t htJ
    have hVA := evalFn_analytic 0 a.v (hYA t htJ) hv0
    have hUA : ∀ i : Fin n, AnalyticAt ℂ (argF Y ((flat a).get i)) (t : ℂ) := fun i =>
      evalFn_analytic _ _ (hYA t htJ) (hlog _ (List.get_mem _ _)).1
    have hd : HasDerivAt (algAntiFn a Y ℓ) (deriv (evalFn 0 a.v Y) t +
        ∑ i : Fin n, coefF ((flat a).get i) *
          (deriv (argF Y ((flat a).get i)) t / argF Y ((flat a).get i) t)) t := by
      rw [show algAntiFn a Y ℓ = fun t : ℝ => evalFn 0 a.v Y t +
          ∑ i : Fin n, coefF ((flat a).get i) * ℓF ((flat a).get i) t from funext hR]
      refine hVA.differentiableAt.hasDerivAt.comp_ofReal.add (HasDerivAt.fun_sum fun i _ => ?_)
      refine HasDerivAt.const_mul _ ?_
      exact contLog_hasDerivAt (hS.mem_nhds ⟨htJ, htZ⟩) (hUA i) (hlog _ (List.get_mem _ _)).2
        (hℓF _ (List.get_mem _ _)).1 (hℓF _ (List.get_mem _ _)).2
    convert hd using 1
    have hcont : ContinuousAt (fun w => deriv (evalFn 0 a.v Y) w +
        ∑ i : Fin n, coefF ((flat a).get i) * logDeriv (argF Y ((flat a).get i)) w) (t : ℂ) := by
      refine hVA.deriv.continuousAt.add ?_
      refine tendsto_finsetSum _ fun i _ => (continuousAt_const.mul ?_).tendsto
      exact ((hUA i).deriv.div (hUA i) (hlog _ (List.get_mem _ _)).2).continuousAt
    rw [AC1.eq_of_punctured (hgA t htJ).continuousAt hcont hid]
    simp only [logDeriv_apply]
  -- the jumps
  have hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℂ, Filter.Tendsto (algAntiFn a Y ℓ) (𝓝[<] z) (𝓝 Lm) ∧
      Filter.Tendsto (algAntiFn a Y ℓ) (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ algJumpLattice a := by
    intro z hzJ _
    obtain ⟨hv0, hlog, hid⟩ := hF z hzJ
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
      ((eventually_nhdsWithin_iff.1 (hZd z hzJ)).and (hJo.mem_nhds hzJ))
    have hside : ∀ y, y ≠ z → dist y z < ε → y ∈ J \ Z := fun y hyz hd =>
      ⟨(hεP hd).2, (hεP hd).1 hyz⟩
    have hl : Set.Ioo (z - ε) z ⊆ J \ Z := fun y hy =>
      hside y hy.2.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hr : Set.Ioo z (z + ε) ⊆ J \ Z := fun y hy =>
      hside y hy.1.ne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    obtain ⟨Lm, Lp, h1, h2, k, hk⟩ := cross_complex (Finset.univ : Finset (Fin n))
      (fun i => coefF ((flat a).get i)) (hgA z hzJ) (evalFn_mero 0 a.v (hYA z hzJ))
      (fun i _ => ⟨evalFn_mero _ _ (hYA z hzJ),
        ord_ne_top_of_mk_ne _ (hlog _ (List.get_mem _ _)).2⟩)
      hid (fun t => evalFn 0 a.v Y t) (Eventually.of_forall fun _ => rfl)
      (fun i => ℓF ((flat a).get i)) (show z - ε < z by linarith) (show z < z + ε by linarith)
      (fun i _ => ⟨(hℓF _ (List.get_mem _ _)).1.mono hl, fun t ht => (hℓF _ (List.get_mem _ _)).2 t (hl ht)⟩)
      (fun i _ => ⟨(hℓF _ (List.get_mem _ _)).1.mono hr, fun t ht => (hℓF _ (List.get_mem _ _)).2 t (hr ht)⟩)
    have hRe : algAntiFn a Y ℓ = fun t : ℝ => evalFn 0 a.v Y t +
        ∑ i ∈ (Finset.univ : Finset (Fin n)), coefF ((flat a).get i) * ℓF ((flat a).get i) t := funext hR
    refine ⟨Lm, Lp, hRe ▸ h1, hRe ▸ h2, ?_⟩
    rw [hk]
    exact mem_algJumpLattice k
  exact cross_globalC hJo hJc hFd hZd hRd (algJumpLattice a) hjump

/-- **AC-2a-S.** An answer holding in every realization is, along A8-B's branch continued on `J` (an open interval
free of real zeros of `T` and of `den`), one antiderivative of the integrand on all of `J`, up to locally constant
jumps in `algJumpLattice a` across the excluded set, which is closed and discrete in `J`. -/
theorem algAnti_interval {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  intro Y
  exact algAnti_core J hJo hJc hdenJ a h (Y := Y) (fun t ht => branchFn_analytic hJc hTJ _ ht₀ c ht)
    (fun t ht => branchFn_branch hT hJc hTJ ht₀ c hc ht) ht₀

/-- **AC-2a-E core (proof refactor, ADR 0068 §15.3).** Continuous logarithms exist along any `Y` analytic at every
point of `J`. -/
theorem algLogs_core (J : Set ℝ) (hJo : IsOpen J) (a : AlgAntider2) {Y : ℂ → ℂ}
    (hYA : ∀ t ∈ J, AnalyticAt ℂ Y (t : ℂ)) :
    ∃ ℓ, ContLogAlg a Y J (exclAlg a Y J) ℓ := by
  classical
  set Z := exclAlg a Y J
  -- `J \ Z` is open: its conditions are open conditions on continuous functions
  have hcont : ∀ p ∈ flat a, ∀ t ∈ J \ Z, ContinuousAt (fun s : ℝ => argF Y p s) t := by
    rintro p hp t ⟨htJ, htZ⟩
    exact ((evalFn_analytic _ _ (hYA t htJ) ((not_excl htJ htZ).2 p hp).1).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)
  have hkc : ∀ (ρ : ℂ) (l : List PQ), Continuous (fun s : ℝ => kxFn ρ l s) := fun ρ l =>
    continuous_iff_continuousAt.2 fun s =>
      (kxFn_analytic ρ l s).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hS : IsOpen (J \ Z) := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨htJ, htZ⟩
    obtain ⟨hv0, hlog⟩ := not_excl htJ htZ
    have h1 : ∀ᶠ s : ℝ in 𝓝 t, kxFn 0 a.v.den s ≠ 0 := (hkc 0 _).continuousAt.eventually_ne hv0
    have h2 : ∀ᶠ s : ℝ in 𝓝 t, ∀ p ∈ (flat a).toFinset, kxFn p.2.1 p.2.2.2.den s ≠ 0 ∧ argF Y p s ≠ 0 :=
      (Filter.eventually_all_finset _).2 fun p hp =>
        ((hkc _ _).continuousAt.eventually_ne (hlog p (List.mem_toFinset.1 hp)).1).and
          ((hcont p (List.mem_toFinset.1 hp) t ⟨htJ, htZ⟩).eventually_ne (hlog p (List.mem_toFinset.1 hp)).2)
    filter_upwards [hJo.mem_nhds htJ, h1, h2] with s hsJ hs1 hs2
    refine ⟨hsJ, fun hsZ => ?_⟩
    obtain ⟨-, h0⟩ := hsZ
    rcases h0 with h0 | ⟨b, hb, ρ, hρ, cu, hcu, h0⟩
    · exact hs1 h0
    · have hp : ((b, ρ, cu) : Trip) ∈ flat a := mem_flat.2 ⟨hb, hρ, hcu⟩
      obtain ⟨e1, e2⟩ := hs2 _ (List.mem_toFinset.2 hp)
      rcases h0 with h0 | h0
      · exact e1 h0
      · exact e2 h0
  have hex : ∀ p : Trip, ∃ ℓ' : ℝ → ℂ, p ∈ flat a →
      ContinuousOn ℓ' (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ' t) = argF Y p t := by
    intro p
    by_cases hp : p ∈ flat a
    · have hc : ContinuousOn (fun s : ℝ => argF Y p s) (J \ Z) := fun t ht => (hcont p hp t ht).continuousWithinAt
      have h0 : ∀ t ∈ J \ Z, argF Y p t ≠ 0 := fun t ht => ((not_excl ht.1 ht.2).2 p hp).2
      obtain ⟨θ, hθc, hθ⟩ := contArg_exists_open (J \ Z) hS _ hc h0
      refine ⟨fun t => (Real.log ‖argF Y p t‖ : ℂ) + θ t * Complex.I, fun _ => ⟨?_, fun t ht => ?_⟩⟩
      · refine ContinuousOn.add ?_ ?_
        · exact Complex.continuous_ofReal.comp_continuousOn
            ((continuous_norm.comp_continuousOn hc).log fun t ht => norm_ne_zero_iff.2 (h0 t ht))
        · exact (Complex.continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const
      · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 t ht))]
        exact (hθ t ht).symm
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose ℓ' hℓ' using hex
  refine ⟨fun b ρ cu => ℓ' (b, ρ, cu), fun b hb ρ hρ cu hcu => ?_⟩
  exact hℓ' (b, ρ, cu) (mem_flat.2 ⟨hb, hρ, hcu⟩)

/-- **AC-2a-E.** The hypotheses can be met: continuous logarithms exist on every such `J`. -/
theorem algLogs_exist {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (a : AlgAntider2) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    ∃ ℓ, ContLogAlg a (branchFn T inp.C.n t₀ c) J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ := by
  have _hT := hT
  have _hc := hc
  exact algLogs_core J hJo a fun t ht => branchFn_analytic hJc hTJ _ ht₀ c ht

/-! ## AC-2a-M: the milestones -/

/-- **AC-2a-M (milestone 3).** -/
theorem interval_M3 {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨hZ, F, hF, hℓ⟩ := algAnti_interval hT J hJo hJc hTJ hdenJ a
    (fun Ck L _ _ _ _ _ _ _ R => h3 ▸ Risch.AlgC.M3.completeOn_M3.sound inp Ck L R) ht₀ c hc
  exact ⟨hZ, F, hF, fun ℓ h => (hℓ ℓ h).2⟩

/-- **AC-2a-M (milestone 2).** -/
theorem interval_M2 {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h2 : integrateM2 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨hZ, F, hF, hℓ⟩ := algAnti_interval hT J hJo hJc hTJ hdenJ a
    (fun Ck L _ _ _ _ _ _ _ R => h2 ▸ completeOn_M2.sound inp Ck L R) ht₀ c hc
  exact ⟨hZ, F, hF, fun ℓ h => (hℓ ℓ h).2⟩

/-- **AC-2a-M (milestone 1, through `toR2`).** -/
theorem interval_M1 {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h1 : toR2 (Risch.AlgC.M1.integrateM1 inp) = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨hZ, F, hF, hℓ⟩ := algAnti_interval hT J hJo hJc hTJ hdenJ a
    (fun Ck L _ _ _ _ _ _ _ R => h1 ▸ (toR2_holds R _ fun _ ha => integrateM1_mu ha).2
      (Risch.AlgC.M1.completeOn_M1.sound inp Ck L R)) ht₀ c hc
  exact ⟨hZ, F, hF, fun ℓ h => (hℓ ℓ h).2⟩

/-- **AC-2a-M (milestone 4, on superelliptic curves: its S3 part).** -/
theorem interval_M4_S3 {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  obtain ⟨hZ, F, hF, hℓ⟩ := algAnti_interval hT J hJo hJc hTJ hdenJ a
    (fun Ck L _ _ _ _ _ _ _ R => h4 ▸ Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R) ht₀ c hc
  exact ⟨hZ, F, hF, fun ℓ h => (hℓ ℓ h).2⟩

end Risch.Analytic.AC2
