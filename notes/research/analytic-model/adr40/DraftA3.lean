import Risch.Analytic.Elementary
import Risch.Trig.Run3
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ADR 0040 (the analytic model, stage A3), draft v1

* **D-C1** `Cset r`, `Ac r`: the exponential's domain at a real point `r`: germs at `r` (complex
  germ field `M (r : ℂ)`) analytic at `r` whose imaginary part on the real axis near `r` is
  `q·t + β` with `q, β ∈ ℚ`. It contains every real-on-ℝ analytic germ and `i(qX + β)`, so
  `e^{iqx}` is in the domain **at every real point** (`iqx_mem`, `exp_ix_defined_at_pi`).
* **D-C2** `Ec`, `Pc`, `Lgc`, `cS r : ExpLog (M r)`: `E = Complex.exp ∘ ·` on `Ac`, `P = E(Ac)`,
  `Lg` its inverse. `E` is injective on `Ac` (`Ec_injOn`: a constant in `Ac` has rational
  imaginary part, and `2πk ∉ ℚ` for `k ≠ 0`).
* **D-C3** `σI r : ℚ(i) →+* M r`, `i ↦ I`.
* **A3-T1** `ran_notElementary_germ`, `integrateExpr_notElementary_germ`: `integrateExpr`'s
  `notElementary` gives, in **every** exp/log structure on **every** germ field `M z₀` where `e`
  is defined, no elementary germ antiderivative of `e`'s value (via T7, the hom form).
* **A3-T2** `routeTrig3_notElementary_germ`: the trig route's (ADR 0024 W10c) analogue, through
  the values field of `e` (`hgen`), T4, T5, T6.
* **A3-B** `cbridge`, **A3-H** `integrateExpr_notElementary_real`: at a real `r` where ADR 0026's
  real readings of `e`'s conditions hold, `e` is defined in `cS r`, its value is the germ of a
  holomorphic `F` with `F t = realValAt t e` for real `t` near `r`, and no elementary germ is an
  antiderivative of `F` at `r`.
* **NV-T** `ell_germ_not_elementary`: for `e = (1 + cos²x)^{−1/2}` (Rubi 4.2.7:205, an elliptic
  integrand) with `routeTrig3`'s `notElementary` (hypothesis `hv`), at **every** real `r` no
  elementary germ is an antiderivative of `F z = exp(−½·log(1 + cos² z))`.
* **NV-E** `gauss_real_not_elementary` (instantiated in `Test/Kernel/`): `integrateExpr exp(−x²)`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build

/-! ## D-C1: the exponential's domain at a real point -/

section Domain

variable (r : ℝ)

/-- **D-C1.** Germs at `r` analytic at `r` whose imaginary part on the real axis near `r` is
`q·t + β`, `q, β ∈ ℚ`. -/
def Cset : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ q β : ℚ,
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = q * t + β) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- **D-C1.** `Cset r` as an additive subgroup. -/
def Ac : AddSubgroup (M (r : ℂ)) where
  carrier := Cset r
  add_mem' := by
    rintro _ _ ⟨f, hf, q, β, hq, rfl⟩ ⟨g, hg, q', β', hq', rfl⟩
    refine ⟨f + g, hf.add hg, q + q', β + β', ?_, rfl⟩
    filter_upwards [hq, hq'] with t h1 h2
    simp only [Pi.add_apply, Complex.add_im, h1, h2]; push_cast; ring
  zero_mem' := ⟨fun _ => 0, analyticAt_const, 0, 0, Eventually.of_forall fun _ => by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩
    refine ⟨-f, hf.neg, -q, -β, ?_, rfl⟩
    filter_upwards [hq] with t h1
    simp only [Pi.neg_apply, Complex.neg_im, h1]; push_cast; ring

open Classical in
/-- **D-C2.** `E = Complex.exp ∘ ·` on the domain (`0` off it). -/
def Ec (a : M (r : ℂ)) : M (r : ℂ) :=
  if h : a ∈ Cset r then
    mk (r : ℂ) (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
  else 0

/-- **D-C2.** `P = E(A)`. -/
def Pc : Set (M (r : ℂ)) := {p | ∃ a ∈ Cset r, Ec r a = p}

open Classical in
/-- **D-C2.** `Lg`: the logarithm in the domain (unique, `Ec_injOn`). -/
def Lgc (p : M (r : ℂ)) : M (r : ℂ) :=
  if h : p ∈ Pc r then h.choose else 0

variable {r}

theorem Ec_mk {f : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hm : mk (r : ℂ) f hf.meromorphicAt ∈ Cset r) :
    Ec r (mk (r : ℂ) f hf.meromorphicAt) = mk (r : ℂ) (Complex.exp ∘ f) hf.cexp.meromorphicAt := by
  rw [Ec, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk (r : ℂ) _ _).1 hm.choose_spec.choose_spec.choose_spec.choose_spec.2.symm
  filter_upwards [this] with z hz
  exact congrArg Complex.exp hz

/-- Real points `r + t`, `t > 0` small, inside a punctured complex neighbourhood and a real one. -/
theorem exists_real_pt {P : ℂ → Prop} {Q : ℝ → Prop} (hP : ∀ᶠ z in 𝓝[≠] (r : ℂ), P z)
    (hQ : ∀ᶠ t : ℝ in 𝓝 r, Q t) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ P ((r + t : ℝ) : ℂ) ∧ Q (r + t) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, P ((r : ℂ) + (t : ℂ)) := (tendsto_seg (r : ℂ)).eventually hP
  have h2 : Tendsto (fun t : ℝ => r + t) (𝓝[>] 0) (𝓝 r) := by
    have : Tendsto (fun t : ℝ => r + t) (𝓝 0) (𝓝 (r + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1, h2.eventually hQ, self_mem_nhdsWithin] with t ht1 ht2 ht3
  exact ⟨ht3, by push_cast; exact ht1, ht2⟩

/-- An affine function `q·t + β` constant near `r` (at `r` and at points `r + t`, `t > 0`) has
`q = 0`. -/
theorem slope_zero {q : ℚ} {c : ℝ} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, (q : ℝ) * t = c) (h0 : c = 0) :
    q = 0 := by
  obtain ⟨t, ht, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  rw [h0] at ht
  exact_mod_cast (mul_eq_zero.mp ht).resolve_right (ne_of_gt hpos)

/-- The key lemma: two domain germs with the same exponential are equal. -/
theorem Ec_injOn {a b : M (r : ℂ)} (ha : a ∈ Cset r) (hb : b ∈ Cset r)
    (h : Ec r a = Ec r b) : a = b := by
  obtain ⟨f, hf, q, β, hq, rfl⟩ := ha
  obtain ⟨g, hg, q', β', hq', rfl⟩ := hb
  rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩, Ec_mk hg ⟨g, hg, q', β', hq', rfl⟩, mk_eq_mk] at h
  rw [mk_eq_mk]
  set k : ℂ → ℂ := fun z => f z - g z with hkdef
  have hk : AnalyticAt ℂ k r := hf.sub hg
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = 1 := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply] at hz
    simp [hkdef, Complex.exp_sub, hz]
  have hr1 : Complex.exp (k r) = 1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  -- `k` is constant near `r`: its values lie in `2πiℤ`, and it is continuous
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k r) (𝓝 (r : ℂ)) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k r)
  have hnear : ∀ᶠ z in 𝓝 (r : ℂ), ‖k z - k r‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r := by
    filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
    have : Complex.exp (k z - k r) = 1 := by rw [Complex.exp_sub, hz, hr1, div_one]
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp this
    rw [hn'] at hn
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [this] at hn
      nlinarith
    rw [hn0] at hn'
    simpa [sub_eq_zero] using hn'
  -- on the real axis: `Im (k r) = (q − q')(r + t) + (β − β')` and `= (q − q')r + (β − β')`
  have hkr_im : (k r).im = (q - q' : ℚ) * r + (β - β' : ℚ) := by
    simp only [hkdef, Complex.sub_im, hq.self_of_nhds, hq'.self_of_nhds]; push_cast; ring
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, ((q - q' : ℚ) : ℝ) * t = 0 := by
    filter_upwards [exists_real_pt hconst (hq.and hq')] with t ht
    obtain ⟨-, h1, h2, h3⟩ := ht
    have := congrArg Complex.im h1
    simp only [hkdef, Complex.sub_im, h2, h3] at this
    rw [hkdef] at hkr_im
    simp only [Complex.sub_im] at hkr_im
    rw [hkr_im] at this
    push_cast at this ⊢; linarith
  have hqq : q - q' = 0 := slope_zero hslope rfl
  -- `k r = 2πin` with `2πn = β − β' ∈ ℚ`, so `n = 0`
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
  have him : (2 * Real.pi) * n = ((β - β' : ℚ) : ℝ) := by
    have := congrArg Complex.im hn
    rw [hkr_im, hqq] at this
    simp at this
    push_cast at this ⊢; linarith
  have hn0 : n = 0 := by
    by_contra hne
    apply irrational_pi
    refine ⟨(β - β') / (2 * n), ?_⟩
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast at him ⊢
    field_simp
    linarith
  have hk0 : k r = 0 := by rw [hn, hn0]; simp
  filter_upwards [hconst] with z hz
  have : f z - g z = 0 := by rw [← hk0]; exact hz
  exact sub_eq_zero.mp this

theorem mem_Pc {a : M (r : ℂ)} (ha : a ∈ Cset r) : Ec r a ∈ Pc r := ⟨a, ha, rfl⟩

theorem Lgc_E {a : M (r : ℂ)} (ha : a ∈ Cset r) : Lgc r (Ec r a) = a := by
  have hp := mem_Pc ha
  rw [Lgc, dif_pos hp]
  exact Ec_injOn hp.choose_spec.1 ha hp.choose_spec.2

variable (r)

/-- **D-C2. The complex exp/log structure at a real point** (ADR 0008 D2's seven laws). -/
def cS : ExpLog (M (r : ℂ)) where
  A := Ac r
  P := Pc r
  E := Ec r
  Lg := Lgc r
  P_ne_zero := by
    rintro _ ⟨_, ⟨f, hf, q, β, hq, rfl⟩, rfl⟩
    rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩]
    exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)
  E_mem := fun a ha => mem_Pc ha
  Lg_mem := by
    rintro p hp
    change Lgc r p ∈ Cset r
    rw [Lgc, dif_pos hp]
    exact hp.choose_spec.1
  E_add := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩ _ ⟨g, hg, q', β', hq', rfl⟩
    have hfg : mk (r : ℂ) (f + g) (hf.add hg).meromorphicAt ∈ Cset r :=
      (Ac r).add_mem ⟨f, hf, q, β, hq, rfl⟩ ⟨g, hg, q', β', hq', rfl⟩
    rw [mk_add, Ec_mk (hf.add hg) hfg, Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩,
      Ec_mk hg ⟨g, hg, q', β', hq', rfl⟩, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Complex.exp_add]
  E_Lg := by
    rintro p hp
    change Ec r (Lgc r p) = p
    rw [Lgc, dif_pos hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => Lgc_E ha
  deriv_E := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩
    rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-- **D-C3.** `ℚ(i) →+* M r`, `i ↦ I`. -/
def σI : Risch.Trig.QI →+* M (r : ℂ) :=
  (QuadraticAlgebra.lift ⟨algebraMap ℂ (M (r : ℂ)) Complex.I, by
    rw [← map_mul, Complex.I_mul_I]; simp⟩).toRingHom

end Domain

/-! ## Sanity tests of D-C1/D-C2 (proved) -/

section Tests

variable {r : ℝ}

/-- Every analytic germ that is real on the real axis near `r` is in the domain. -/
theorem real_mem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hre : ∀ᶠ t : ℝ in 𝓝 r, (f t).im = 0) :
    mk (r : ℂ) f hf.meromorphicAt ∈ Cset r :=
  ⟨f, hf, 0, 0, by simpa using hre, rfl⟩

/-- **The lead's first task (§3.1(d)).** `i(qX + β)` is in the domain at every real point. -/
theorem iqx_mem (q β : ℚ) :
    mk (r : ℂ) (fun z => Complex.I * (q * z + β))
      ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const))).meromorphicAt
      ∈ Cset r := by
  refine ⟨_, (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)),
    q, β, Eventually.of_forall fun t => ?_, rfl⟩
  simp

/-- A constant in the domain has rational imaginary part. Negative control: `iπ` (so `log(−1)`)
and `2πi` are not in the domain. -/
theorem const_mem_im {c : ℂ} (h : algebraMap ℂ (M (r : ℂ)) c ∈ Cset r) : ∃ β : ℚ, c.im = β := by
  obtain ⟨f, hf, q, β, hq, hfe⟩ := h
  have hfe' : (fun _ => c) =ᶠ[𝓝[≠] (r : ℂ)] f := (mk_eq_mk (r : ℂ) _ _).1 hfe
  have hfr : c = f r := eq_of_punctured (r : ℂ) continuousAt_const hf.continuousAt hfe'
  have hcr : c.im = q * r + β := by rw [hfr]; exact hq.self_of_nhds
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, (q : ℝ) * t = 0 := by
    filter_upwards [exists_real_pt hfe' hq] with t ht
    obtain ⟨-, h1, h2⟩ := ht
    rw [← h1] at h2
    rw [hcr] at h2
    linarith
  have hq0 : q = 0 := slope_zero hslope rfl
  exact ⟨β, by rw [hcr, hq0]; simp⟩

theorem piI_not_mem : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := by
  intro h
  obtain ⟨β, hβ⟩ := const_mem_im h
  simp at hβ
  exact irrational_pi ⟨β, hβ.symm⟩

theorem twoPiI_not_mem : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := by
  intro h
  obtain ⟨β, hβ⟩ := const_mem_im h
  simp at hβ
  exact irrational_pi ⟨β / 2, by push_cast; linarith⟩

end Tests

/-! ## A3-T1: `integrateExpr`'s `notElementary` in every germ structure (via T7) -/

section TransferExpr

/-- **A3-T1 (any checked certificate, rule 9c).** If `risch` answers `notElementary` on the tower and
value that a checked certificate computes from `e`, then in every exp/log structure on every germ
field `M z₀` in which `e` is defined at `X z₀`, no elementary germ is an antiderivative of `e`'s
value. Proved: `repOf_sound` gives the differential hom, T7 does the rest. -/
theorem ran_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (hr : risch o.T o.top = .notElementary) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) := by
  obtain ⟨-, -, hrep⟩ := repOf_sound (L := M z₀) e c o h
  obtain ⟨φ, ⟨hD, -, -⟩, htop⟩ := hrep S (X z₀) (X_deriv z₀) hdef
  rw [← htop]
  exact risch_notElementary_germ o.T o.top hr φ hD

/-- **A3-T1 (`integrateExpr`).** -/
theorem integrateExpr_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  ran_notElementary_germ e c o h (integrateExpr_ran e c o h _ hr).symm z₀ S hdef

end TransferExpr

/-! ## A3-T2: the trig route's `notElementary` in every germ structure -/

section TransferTrig

open Risch.M2I Risch.Trig Risch.Route

/-- **A3-T2.** If `routeTrig3` answers `notElementary` on `e`, then in every exp/log structure on
every germ field `M z₀` in which `e` is defined at `X z₀` (constants read by any `σ` into the
constants), no elementary germ is an antiderivative of `e`'s value. *Plan:* `K` := the values
field `ℂ(X, values of e's subterms)` (an `ExprK` copy of `Risch/Trig/Model.lean`'s
`valField_stable`/`valField_model`, with `restrictExpLog` reused as it is); W10c
(`routeTrig3_notElementary`) on `K` gives `¬ HasElementaryIntegralAnyConstants K`; then T4
(`not_elemOver_of_formal`), T5 (`elemOver_mono`) and T6 (`ratZ_le_of_deriv_one`, `X ∈ K`). -/
theorem routeTrig3_notElementary_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (z₀ : ℂ) (σ : QI →+* M z₀)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval σ S (X z₀) := by
  sorry

end TransferTrig

/-! ## A3-B, A3-H: real readings at real points -/

section Real

open Risch.Interval

/-- **A3-B (the complex bridge).** If every subterm's own condition of `e` holds in ADR 0026's
real reading at `r`, then `e` is defined in `cS r` at `X r`, and its value is the germ of a
function `F` analytic at `r`, real on the real axis near `r`, with `F t = realValAt t e` there.
*Plan:* induction on `e` as `bridge` (`Risch/Analytic/Real.lean`), with `Complex.exp ∘ F` and
`Complex.log ∘ F` (`AnalyticAt.clog`: `F r = realValAt r a > 0` is in the slit plane);
`real_mem` for `exp`'s argument and for `log`'s value (`Complex.ofReal_log`), `Ec_mk`. -/
theorem cbridge (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    e.Defined (cS r) (X (r : ℂ)) ∧ ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r,
      e.eval (cS r) (X (r : ℂ)) = mk (r : ℂ) F hF.meromorphicAt ∧
      ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ) := by
  sorry

/-- **A3-H (the real-point headline).** If `integrateExpr e` answers `notElementary`, then at
every real `r` where ADR 0026's real readings of `e`'s conditions hold, the real function
`t ↦ realValAt t e` near `r` is the restriction of a function `F` analytic at `r`, and **no
elementary germ at `r` is an antiderivative of `F`**. Proved from A3-B and A3-T1. -/
theorem integrateExpr_notElementary_real (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (r : ℝ)
    (hcond : ∀ c ∈ e.conditions, c.RealHoldsAt r) :
    ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r, (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨hdef, F, hF, hev, hre⟩ :=
    cbridge r e (fun s hs => (realLocal_of_conditions r hcond) s hs)
  exact ⟨F, hF, hre, hev ▸ integrateExpr_notElementary_germ e c o h hr r (cS r) hdef⟩

end Real

/-! ## NV-T: a trig integrand at every real point -/

section NVT

open Risch.M2I Risch.Trig Risch.Route

/-- `(1 + cos²x)^{−1/2}` as ADR 0024's corpus writes it (Rubi 4.2.7:205). -/
def eEll : ExprK QI :=
  .exp (.mul (.cst ((-1/2 : ℚ) : QI)) (.log (.add (.cst ((1 : ℚ) : QI))
    (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2))))

/-- Its honest function: `exp(−½·log(1 + cos² z))`. -/
def ellF (z : ℂ) : ℂ := Complex.exp (-(1/2) * Complex.log (1 + Complex.cos z ^ 2))

theorem ellF_analytic (r : ℝ) : AnalyticAt ℂ ellF r := by
  have h1 : AnalyticAt ℂ (fun z => 1 + Complex.cos z ^ 2) r :=
    analyticAt_const.add (Complex.analyticAt_cos.pow 2)
  have h2 : (1 + Complex.cos r ^ 2) ∈ Complex.slitPlane := by
    have : (1 + Complex.cos r ^ 2) = ((1 + Real.cos r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  exact (analyticAt_const.mul (h1.clog h2)).cexp

/-- **NV-T, definedness and value.** At every real `r`, `eEll` is defined in `cS r` (its
`e^{±ix}` through `iqx_mem`; `1 + cos²` real and `≥ 1` on the reals, so in `Pc` with a real
logarithm) and its value is the germ of `ellF`. *Plan:* unfold `Defined`/`eval`; `Ec_mk` on
`±iX`; `cos z = (e^{iz} + e^{−iz})/2`; `Lgc (mk (1 + cos²)) = mk (log ∘ (1 + cos²))` by
`Lgc_E` and `real_mem` (`Complex.ofReal_log`, `Complex.ofReal_cos`). -/
theorem eEll_defined_eval (r : ℝ) :
    eEll.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      eEll.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  sorry

/-- **NV-T.** If `routeTrig3` answers `notElementary` on `(1 + cos²x)^{−1/2}`, then at **every**
real `r` no elementary germ is an antiderivative of `exp(−½·log(1 + cos² z))`. The verdict is
`#guard`-checked in `Test/NonVacS7d.lean`'s family (`Test/RouteNorm03.lean`, entry 205); its
kernel proof does not fit `Test/`'s budgets (probe: killed at 101 s, 19.9 GB), so `hv` stays a
hypothesis (as A1's NV1 kept `hg` until `gaussian_risch`). -/
theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)
    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hdef, hval⟩ := eEll_defined_eval r
  rw [← hval]
  refine routeTrig3_notElementary_germ pr pr2 eEll hv r (σI r) (fun c => ?_) (cS r) hdef
  exact Risch.deriv_eq_zero_of_isAlgebraic
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom _)

end NVT

end Risch.Analytic
