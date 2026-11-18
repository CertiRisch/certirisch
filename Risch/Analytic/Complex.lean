import Risch.Analytic.Elementary
import Risch.Trig.Run3
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ADR 0040 stage A3a: the complex exp/log structure at a real point

Signed off by the lead (2026-11-18) as ADR 0040 draft v3 (`notes/decisions/0040-analytic-a3.md`,
Appendix A). This file is that draft's D-C1 to D-C4 sections, its proved sanity lemmas and A3-T1,
as signed off.

* **D-C1** `ImAdm`, `Cset r`, `Ac r`: the exponential's domain at a real point `r`: germs at `r`
  (complex germ field `M (r : ℂ)`) analytic at `r` whose imaginary part on the real axis near `r`
  is the restriction of a `u : ℝ → ℝ`, real-analytic on a neighbourhood of `[0, r]`, with
  `u 0 ∈ ℚ`. It contains every real-on-ℝ analytic germ, `i(qX + β)` (`q ∈ ℝ`, `β ∈ ℚ`) and `iX²`,
  so `e^{iqx}` is in the domain **at every real point** (`iqx_mem`). It cannot contain the
  logarithm of a negative real germ (`neg_not_mem_Pc`).
* **D-C2** `Ec`, `Pc`, `Lgc`, `cS r : ExpLog (M r)`: `E = Complex.exp ∘ ·` on `Ac`, `P = E(Ac)`,
  `Lg` its inverse. `E` is injective on `Ac` (`Ec_injOn`: by the identity theorem on `[0, r]` a
  constant in `Ac` has rational imaginary part, and `2πk ∉ ℚ` for `k ≠ 0`).
* **D-C3** `σI r : ℚ(i) →+* M r`, `i ↦ I`.
* **D-C4** `σC : ℚ(i) →+* ℂ` and `cval`, the pointwise complex reading of an `ExprK ℚ(i)` (A3-D's
  hypotheses and value only), with their sanity lemmas `σC_ι`, `cval_eEll`, `eEll_hlog`,
  `eEll_hnz` on NV-T's integrand `eEll` (`eEll_toTrig`: `toTrig` accepts it, by the kernel).
* **A3-T1** `ran_notElementary_germ`, `integrateExpr_notElementary_germ`: `integrateExpr`'s
  `notElementary` gives, in **every** exp/log structure on **every** germ field `M z₀` where `e`
  is defined, no elementary germ antiderivative of `e`'s value (via T7, the hom form).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build

/-! ## D-C1: the exponential's domain at a real point -/

section Domain

/-- **D-C1 (the admissible imaginary parts at `r`; v3, re-review L-2).** `u : ℝ → ℝ`
real-analytic at every point of `[0, r]` (`Set.uIcc 0 r`) with `u 0 ∈ ℚ`. Per point, but canonical
(independent of the expression; for a germ, `u` is fixed near `r`, hence on `[0, r]` by the identity
theorem, so `u 0 ∈ ℚ` is a property of the germ). It contains every affine `q·t + β` with `q ∈ ℝ`,
`β ∈ ℚ`, and `t²`, `cos t`, `arctan t`, and `1/(t − 5)` for `r < 5` (v2's anchor on all of `ℝ`
did not); by the identity theorem on `[0, r]` a constant in it is rational (`ImAdm.eq_at_zero`),
which is what excludes `iπ` and `2πi`. -/
def ImAdm (r : ℝ) (u : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β

theorem ImAdm.add {r : ℝ} {u v : ℝ → ℝ} (hu : ImAdm r u) (hv : ImAdm r v) : ImAdm r (u + v) := by
  obtain ⟨hu, β, hβ⟩ := hu; obtain ⟨hv, β', hβ'⟩ := hv
  exact ⟨hu.add hv, β + β', by simp [hβ, hβ']⟩

theorem ImAdm.neg {r : ℝ} {u : ℝ → ℝ} (hu : ImAdm r u) : ImAdm r (-u) := by
  obtain ⟨hu, β, hβ⟩ := hu
  exact ⟨hu.neg, -β, by simp [hβ]⟩

theorem ImAdm.sub {r : ℝ} {u v : ℝ → ℝ} (hu : ImAdm r u) (hv : ImAdm r v) : ImAdm r (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem ImAdm.const {r : ℝ} (β : ℚ) : ImAdm r (fun _ => (β : ℝ)) := ⟨analyticOnNhd_const, β, rfl⟩

theorem ImAdm.affine {r : ℝ} (q : ℝ) (β : ℚ) : ImAdm r (fun t => q * t + β) :=
  ⟨(analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const, β, by simp⟩

/-- The identity theorem on `[0, r]` (connected): an admissible `u` equal to `c` near `r` is `c`
at `0`. -/
theorem ImAdm.eq_at_zero {r : ℝ} {u : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u (Set.uIcc 0 r)) {c : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 r, u t = c) : u 0 = c :=
  hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_uIcc
    Set.right_mem_uIcc h Set.left_mem_uIcc

variable (r : ℝ)

/-- **D-C1.** Germs at `r` analytic at `r` whose imaginary part on the real axis near `r` is an
admissible `u` (`ImAdm r`). -/
def Cset : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ u : ℝ → ℝ, ImAdm r u ∧
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- **D-C1.** `Cset r` as an additive subgroup. -/
def Ac : AddSubgroup (M (r : ℂ)) where
  carrier := Cset r
  add_mem' := by
    rintro _ _ ⟨f, hf, u, hu, hfu, rfl⟩ ⟨g, hg, v, hv, hgv, rfl⟩
    refine ⟨f + g, hf.add hg, u + v, hu.add hv, ?_, rfl⟩
    filter_upwards [hfu, hgv] with t h1 h2
    simp only [Pi.add_apply, Complex.add_im, h1, h2]
  zero_mem' := ⟨fun _ => 0, analyticAt_const, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0,
    Eventually.of_forall fun _ => by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
    refine ⟨-f, hf.neg, -u, hu.neg, ?_, rfl⟩
    filter_upwards [hfu] with t h1
    simp only [Pi.neg_apply, Complex.neg_im, h1]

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
  rw [Ec, dite_eq_left hm, mk_eq_mk]
  have := (mk_eq_mk (r : ℂ) _ _).1 hm.choose_spec.choose_spec.choose_spec.2.2.symm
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

/-- A property on a punctured complex neighbourhood of `r` that also holds at `r` holds at the
real points near `r`. -/
theorem real_near {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (r : ℂ), P z) (h0 : P r) :
    ∀ᶠ t : ℝ in 𝓝 r, P t := by
  have h' : ∀ᶠ z in 𝓝 (r : ℂ), P z := by
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with z hz
    by_cases hzr : z = r
    · rw [hzr]; exact h0
    · exact hz (Set.mem_compl_singleton_iff.mpr hzr)
  exact (Complex.continuous_ofReal.tendsto r).eventually h'

/-- An analytic `k` whose exponential is constant on a punctured neighbourhood of `r` is constant
there (its values lie in `k r + 2πiℤ`, and it is continuous). -/
theorem const_of_exp_const {k : ℂ → ℂ} (hk : AnalyticAt ℂ k r)
    (hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = Complex.exp (k r)) :
    ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k r) (𝓝 (r : ℂ)) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k r)
  have hnear : ∀ᶠ z in 𝓝 (r : ℂ), ‖k z - k r‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
  have : Complex.exp (k z - k r) = 1 := by
    rw [Complex.exp_sub, hz, div_self (Complex.exp_ne_zero _)]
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

/-- A constant in the domain has rational imaginary part (identity theorem on `[0, r]`). Negative
control: `iπ` (so `log(−1)`) and `2πi` are not in the domain. -/
theorem const_mem_im {c : ℂ} (h : algebraMap ℂ (M (r : ℂ)) c ∈ Cset r) : ∃ β : ℚ, c.im = β := by
  obtain ⟨f, hf, u, hu, hfu, hfe⟩ := h
  have hfe' : (fun _ => c) =ᶠ[𝓝[≠] (r : ℂ)] f := (mk_eq_mk (r : ℂ) _ _).1 hfe
  have hfr : c = f r := eq_of_punctured (r : ℂ) continuousAt_const hf.continuousAt hfe'
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, u t = c.im := by
    filter_upwards [real_near (P := fun z => c = f z) hfe' hfr, hfu] with t h1 h2
    rw [← h2, ← h1]
  obtain ⟨β, hβ⟩ := hu.2
  exact ⟨β, by rw [← ImAdm.eq_at_zero hu.1 hreal, hβ]⟩

/-- The key lemma: two domain germs with the same exponential are equal. -/
theorem Ec_injOn {a b : M (r : ℂ)} (ha : a ∈ Cset r) (hb : b ∈ Cset r)
    (h : Ec r a = Ec r b) : a = b := by
  obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
  obtain ⟨g, hg, v, hv, hgv, rfl⟩ := hb
  rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, Ec_mk hg ⟨g, hg, v, hv, hgv, rfl⟩, mk_eq_mk] at h
  rw [mk_eq_mk]
  set k : ℂ → ℂ := fun z => f z - g z with hkdef
  have hk : AnalyticAt ℂ k r := hf.sub hg
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = 1 := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply] at hz
    simp [hkdef, Complex.exp_sub, hz]
  have hr1 : Complex.exp (k r) = 1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r :=
    const_of_exp_const hk (by rw [hr1]; exact hexp)
  -- on the real axis near `r`: `u − v = Im k = Im (k r)`; so `(u − v) 0 = Im (k r)`
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, (u - v) t = (k r).im := by
    filter_upwards [real_near (P := fun z => k z = k r) hconst rfl, hfu, hgv] with t h1 h2 h3
    have e1 : (k t).im = u t - v t := by simp only [hkdef, Complex.sub_im, h2, h3]
    rw [Pi.sub_apply, ← e1, h1]
  have h0 := ImAdm.eq_at_zero (hu.1.sub hv.1) hreal
  -- `k r = 2πin` with `2πn = β − β' ∈ ℚ`, so `n = 0`
  obtain ⟨β, hβ⟩ := hu.2
  obtain ⟨β', hβ'⟩ := hv.2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
  have him : (2 * Real.pi) * n = ((β - β' : ℚ) : ℝ) := by
    have := congrArg Complex.im hn
    simp at this
    rw [Pi.sub_apply, hβ, hβ'] at h0
    push_cast at h0 ⊢; linarith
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
  rw [Lgc, dite_eq_left hp]
  exact Ec_injOn hp.choose_spec.1 ha hp.choose_spec.2

variable (r)

/-- **D-C2. The complex exp/log structure at a real point** (ADR 0008 D2's seven laws). -/
def cS : ExpLog (M (r : ℂ)) where
  A := Ac r
  P := Pc r
  E := Ec r
  Lg := Lgc r
  P_ne_zero := by
    rintro _ ⟨_, ⟨f, hf, u, hu, hfu, rfl⟩, rfl⟩
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩]
    exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)
  E_mem := fun a ha => mem_Pc ha
  Lg_mem := by
    rintro p hp
    change Lgc r p ∈ Cset r
    rw [Lgc, dite_eq_left hp]
    exact hp.choose_spec.1
  E_add := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩ _ ⟨g, hg, v, hv, hgv, rfl⟩
    have hfg : mk (r : ℂ) (f + g) (hf.add hg).meromorphicAt ∈ Cset r :=
      (Ac r).add_mem ⟨f, hf, u, hu, hfu, rfl⟩ ⟨g, hg, v, hv, hgv, rfl⟩
    rw [mk_add, Ec_mk (hf.add hg) hfg, Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩,
      Ec_mk hg ⟨g, hg, v, hv, hgv, rfl⟩, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Complex.exp_add]
  E_Lg := by
    rintro p hp
    rw [Lgc, dite_eq_left hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => Lgc_E ha
  deriv_E := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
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

section Sanity

variable {r : ℝ}

/-- Every analytic germ that is real on the real axis near `r` is in the domain. -/
theorem real_mem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hre : ∀ᶠ t : ℝ in 𝓝 r, (f t).im = 0) :
    mk (r : ℂ) f hf.meromorphicAt ∈ Cset r :=
  ⟨f, hf, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0, by simpa using hre, rfl⟩

/-- **The lead's first task (§3.1(d)).** `i(qX + β)` (`q ∈ ℝ`, `β ∈ ℚ`) is in the domain at every
real point. -/
theorem iqx_mem (q : ℝ) (β : ℚ) :
    mk (r : ℂ) (fun z => Complex.I * (q * z + β))
      ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const))).meromorphicAt
      ∈ Cset r := by
  refine ⟨_, (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)),
    _, ImAdm.affine q β, Eventually.of_forall fun t => ?_, rfl⟩
  simp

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

/-- **H-1's exclusion (proved).** A germ real on the real axis near `r` and negative at `r` has no
logarithm in `cS r`: `exp g = F` with `g` in the domain would make `g − log(−F)` a domain germ with
constant value in `iπ(2ℤ + 1)`, whose imaginary part is not rational. So the trig route's
negative-radicand entries (192, 197, 206, 211: `A = −1 − cos²`) are undefined in `cS r` at every
real `r`; their function-level reading is A4's (the per-expression family). -/
theorem neg_not_mem_Pc {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r)
    (hre : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = 0) (hneg : (F r).re < 0) :
    mk (r : ℂ) F hF.meromorphicAt ∉ Pc r := by
  rintro ⟨a, ha, hEa⟩
  obtain ⟨g, hg, u, hu, hgu, rfl⟩ := ha
  rw [Ec_mk hg ⟨g, hg, u, hu, hgu, rfl⟩, mk_eq_mk] at hEa
  have hFr : (F r).im = 0 := hre.self_of_nhds
  have hslit : -F r ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith
  have hg0 : AnalyticAt ℂ (fun z => Complex.log (-F z)) r := hF.neg.clog hslit
  have hpos : ∀ᶠ t : ℝ in 𝓝 r, 0 < (-F t).re := by
    have hc : ContinuousAt (fun t : ℝ => (-F t).re) r :=
      Complex.continuous_re.continuousAt.comp
        (hF.neg.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact hc.eventually (lt_mem_nhds (by simp; linarith))
  have hg0re : ∀ᶠ t : ℝ in 𝓝 r, (Complex.log (-F t)).im = 0 := by
    filter_upwards [hpos, hre] with t h1 h2
    have : -F t = (((-F t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [this, ← Complex.ofReal_log h1.le]; exact Complex.ofReal_im _
  set k : ℂ → ℂ := fun z => g z - Complex.log (-F z) with hkdef
  have hk : AnalyticAt ℂ k r := hg.sub hg0
  have hkmem : mk (r : ℂ) k hk.meromorphicAt ∈ Cset r := by
    refine ⟨k, hk, u, hu, ?_, rfl⟩
    filter_upwards [hgu, hg0re] with t h1 h2
    simp only [hkdef, Complex.sub_im, h1, h2, sub_zero]
  have hFne : ∀ᶠ z in 𝓝 (r : ℂ), F z ≠ 0 := hF.continuousAt.eventually_ne (fun h0 => by
    rw [h0] at hneg; simp at hneg)
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = -1 := by
    filter_upwards [hEa, nhdsWithin_le_nhds hFne] with z hz hne
    simp only [Function.comp_apply] at hz
    simp only [hkdef, Complex.exp_sub, hz, Complex.exp_log (neg_ne_zero.mpr hne)]
    field_simp
  have hr1 : Complex.exp (k r) = -1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r :=
    const_of_exp_const hk (by rw [hr1]; exact hexp)
  have hc : algebraMap ℂ (M (r : ℂ)) (k r) ∈ Cset r := by
    have : algebraMap ℂ (M (r : ℂ)) (k r) = mk (r : ℂ) k hk.meromorphicAt :=
      (mk_eq_mk (r : ℂ) _ _).2 (by filter_upwards [hconst] with z hz; exact hz.symm)
    rw [this]; exact hkmem
  obtain ⟨β, hβ⟩ := const_mem_im hc
  have h1 : Complex.exp (k r - Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_sub, hr1, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : Real.pi * (2 * n + 1) = β := by
    have := congrArg Complex.im hn
    simp at this
    rw [← hβ]; linarith
  apply irrational_pi
  refine ⟨β / (2 * n + 1), ?_⟩
  have : (2 * (n : ℝ) + 1) ≠ 0 := by
    have : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  push_cast
  field_simp
  linarith

/-- Germ uniqueness: two functions analytic at `r` that agree at the real points near `r` have
the same germ (identity theorem; the real points accumulate at `r`). -/
theorem mk_eq_of_real {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F r) (hG : AnalyticAt ℂ G r)
    (h : ∀ᶠ t : ℝ in 𝓝 r, F t = G t) :
    mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) G hG.meromorphicAt := by
  rw [mk_eq_mk]
  have hfr : ∃ᶠ z in 𝓝[≠] (r : ℂ), F z = G z := by
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, F ((r : ℂ) + (t : ℂ)) = G ((r : ℂ) + (t : ℂ)) := by
      filter_upwards [exists_real_pt (P := fun _ => True) (Eventually.of_forall fun _ => trivial) h]
        with t ht
      obtain ⟨-, -, h3⟩ := ht
      push_cast at h3; exact h3
    exact (tendsto_seg (r : ℂ)).frequently h2.frequently
  exact nhdsWithin_le_nhds ((hF.frequently_eq_iff_eventually_eq hG).1 hfr)

end Sanity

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

/-! ## D-C4: the pointwise complex reading (A3-D's hypotheses and value) -/

section TrigDefined

open Risch.M2I Risch.Trig Risch.Route

/-- `ℚ(i) →+* ℂ`, `i ↦ I` (the constants' complex values). -/
def σC : QI →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I, by rw [Complex.I_mul_I]; simp⟩).toRingHom

/-- **The complex reading of an `ExprK ℚ(i)`** (principal `Complex.log`; used only to state A3-D's
hypotheses and value, not a semantics of `ExprK`: L5 leaves a branch-consistent `ExprK` reading to
A4). -/
def cval : ExprK QI → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => σC c
  | .add a b => fun z => cval a z + cval b z
  | .mul a b => fun z => cval a z * cval b z
  | .neg a => fun z => -cval a z
  | .inv a => fun z => (cval a z)⁻¹
  | .zpow a k => fun z => cval a z ^ k
  | .exp a => fun z => Complex.exp (cval a z)
  | .log a => fun z => Complex.log (cval a z)

/-- **D-C4 sanity (re-review M-1(a)).** `σC` sends `i` to `I`. -/
theorem σC_ι : σC ι = Complex.I := by
  simp [σC, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]

/-- `cos z` in the shape `cval` reads it from ADR 0018's spelling. -/
theorem cos_σC (z : ℂ) (c : ℚ) (hc : c = 2) :
    (Complex.exp (σC ι * z) + Complex.exp (-(σC ι * z))) * (σC (c : QI))⁻¹ = Complex.cos z := by
  subst hc
  rw [σC_ι, map_ratCast, Complex.cos]
  push_cast
  ring_nf

end TrigDefined

/-! ## NV-T's integrand, and D-C4's sanity lemmas on it -/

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

/-- **D-C4 sanity (re-review M-1(a)).** `cval eEll = ellF`. -/
theorem cval_eEll : cval eEll = ellF := by
  funext z
  simp only [eEll, cval]
  rw [cos_σC z 2 rfl, ellF, map_ratCast, map_ratCast]
  push_cast
  ring_nf
  norm_num

/-- **M-1(a).** `eEll` meets A3-D's `log` hypothesis at every real `r`: its one `log` argument is
`1 + cos²`, real on `ℝ` and `≥ 1`. -/
theorem eEll_hlog (r : ℝ) : ∀ a, ExprK.log a ∈ eEll.subterms →
    (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re := by
  intro a ha
  rw [ExprK.mem_subterms] at ha
  have key : ∀ s ∈ eEll.allSub, ∀ b, s = ExprK.log b → b = (.add (.cst ((1 : ℚ) : QI))
      (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
        (.inv (.cst ((2 : ℚ) : QI)))) 2)) := by
    simp [eEll, ExprK.allSub]
  obtain rfl := key _ ha a rfl
  have hc : ∀ t : ℝ, cval (.add (.cst ((1 : ℚ) : QI))
      (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
        (.inv (.cst ((2 : ℚ) : QI)))) 2)) t = ((1 + Real.cos t ^ 2 : ℝ) : ℂ) := by
    intro t
    simp only [cval]
    rw [cos_σC (t : ℂ) 2 rfl, map_ratCast]
    push_cast
    simp
  refine ⟨Eventually.of_forall fun t => by rw [hc]; exact Complex.ofReal_im _, ?_⟩
  rw [hc, Complex.ofReal_re]
  positivity

/-- **M-1(a).** `eEll`'s one `nonzero` condition is `cval (cst 2) = 2 ≠ 0`. -/
theorem eEll_hnz (r : ℝ) : ∀ a, ExprK.Cond.nonzero a ∈ eEll.conditions → cval a r ≠ 0 := by
  intro a ha
  rw [ExprK.conditions, List.mem_filterMap] at ha
  obtain ⟨s, hs, hf⟩ := ha
  rw [ExprK.mem_subterms] at hs
  revert s
  simp only [eEll, ExprK.allSub]
  simp
  rintro rfl
  simp [cval]

/-- **M-1(b).** `toTrig` accepts `eEll` (kernel). -/
theorem eEll_toTrig : toTrig eEll ≠ none := by decide +kernel

end NVT

end Risch.Analytic
