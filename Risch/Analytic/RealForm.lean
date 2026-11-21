import Risch.Analytic.Glue
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# ADR 0050 (stage A6b): the real form on intervals

Signed off by the lead (2026-11-21) as draft v1; built as A6b-b with the review's Lows folded in
(`notes/reviews/2026-11-21-adr50.md`): the D-V docstring (L-5), `isRep_unique` and
`realRep_family_indep` (L-6, the A6a handover note's item 3; the reviewer's proofs), and
`realRep_real` (the lead's Q5 answer). Tests: `Test/Adr50.lean`, `Test/Kernel/Adr50Roots.lean`,
`Test/Kernel/Adr50LogAtan.lean`; statements checked by `Test/Adr50Statements.lean`.

From ADR 0049 (A6a: coherence, discreteness, non-vacuity, branch independence) and the A6 scoping
report's §3 (A6-R), with the lead's decisions (1) the real form `G_ℝ` is the headline and
(2) non-real root pairs by an implicit continuous argument.

* **D-V `RealRep J p V`**: a function `V : ℝ → ℂ` represents a family of germs `p` on `J ⊆ ℝ`
  if, near each `t ∈ J`, `V` is the restriction to `ℝ` of an analytic `g` whose germ is `p t`
  (on a full real neighbourhood of `t`, `t` included).
* **D-θ `ContArg J S θ`**: `θ` is a continuous argument of `S` on `J`.
* **D-G `realForm c V U S θ`**: the certificate's real formula
  `Re V + Σ cᵢ·log‖Uᵢ‖ + Σ_rs Σ_α (Re α·log‖S_α‖ − Im α·θ_α)`.
* **A6b-S** `realForm_hasDerivAt_struct`: for **any** checked certificate, the run's maps on an
  open `J` where ADR 0026's conditions hold, and **any** representatives and continuous arguments
  with the log arguments and root-sum terms nonzero on `J` (no excluded point in `J`), `G_ℝ` is an
  antiderivative of the real integrand at every point of `J`.
* **A6b-R** `realForm_hasDerivAt`: the same for `integrateExpr`'s `integral` answer (the headline).
* **A6b-E** `realForm_reps_exist`: on an open **convex** `J` free of excluded points, the
  representatives and continuous arguments exist (A6a's coherence glues the germs' values;
  continuous arguments by lifting through `exp`).
* **A6b-NV** `realForm_nonvacuous`: for an `integral` answer with a real point `r` where ADR 0026's
  conditions hold, every right-neighbourhood `(r, r + ε)` contains an open interval on which every
  hypothesis of A6b-R is met and its conclusion holds. The interval excludes `r`, as it must in
  general (`r` may be an excluded point).
* **Uniqueness and realness** (ADR 0050 review L-6, the A6a handover note's item 3, and the lead's
  Q5 answer): `isRep_unique` (the run's map at a real point with the conditions is unique),
  `realRep_family_indep` (representatives for two families agree on `J`, so `G_ℝ` does not depend
  on the family), `realRep_real` (every tower element's representative is real on `J`).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

/-! ## Definitions for sign-off -/

/-- **D-V (for sign-off).** `V : ℝ → ℂ` **represents** the family of germs `p` on `J` if near each
`t ∈ J` it is the restriction to `ℝ` of a function `g` analytic at `t` whose germ is `p t`. The
equality holds on a full real neighbourhood of `t`, **`t` included**: so `V` is locally the
restriction of one analytic function, hence continuous (`RealRep.continuousOn`), and
representatives glue without assuming coherence (A6b-S takes no coherence). A pointwise clause
`V t = g t` would also pin `V t`, and for a coherent family gives this one (ADR 0050 review L-5);
uniqueness is `realRep_unique`. -/
def RealRep (J : Set ℝ) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ)) (V : ℝ → ℂ) : Prop :=
  ∀ t (ht : t ∈ J), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
    p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s

/-- **D-θ (for sign-off).** `θ` is a **continuous argument** of `S` on `J`:
`S t = ‖S t‖·exp(iθ t)` at every `t ∈ J`, with `θ` continuous on `J`. -/
def ContArg (J : Set ℝ) (S : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ J ∧ ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I)

/-- **D-G (for sign-off).** The certificate's **real form**: with `V` the value of `v`, `U u` the
value of the log argument `u`, `S rs α` that of the root-sum term `S_rs(α)` and `θ rs α` an
argument of it,
`G_ℝ(t) = Re V(t) + Σ cᵢ·log‖Uᵢ(t)‖ + Σ_rs Σ_{α ∈ rootsC rs} (Re α·log‖S_α(t)‖ − Im α·θ_α(t))`.
For a real root `α` the term is `α·log|S_α|`; for a non-real one it is `Re(α·Λ)` with `Λ` the
continuous logarithm `log‖S_α‖ + iθ_α` (the arctangent form, implicitly). The sums are the
certificate's lists, as in `antiGerm` (ADR 0042's D-A). -/
def realForm {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (V : ℝ → ℂ)
    (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ) (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum

/-! ## Helpers -/

/-- A complex neighbourhood statement restricts to a real one. -/
theorem ev_real {t : ℝ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (t : ℂ), P z) :
    ∀ᶠ s : ℝ in 𝓝 t, P s :=
  (Complex.continuous_ofReal.tendsto t).eventually h

/-- Two analytic functions with the same germ agree on a full neighbourhood. -/
theorem eq_nhds_of_mk {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (h : mk z₀ f hf.meromorphicAt = mk z₀ g hg.meromorphicAt) : ∀ᶠ z in 𝓝 z₀, f z = g z := by
  have h1 : f =ᶠ[𝓝[≠] z₀] g := (mk_eq_mk z₀ _ _).1 h
  have h2 : f z₀ = g z₀ := eq_of_punctured z₀ hf.continuousAt hg.continuousAt h1
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz
  by_cases hz0 : z = z₀
  · subst hz0; exact h2
  · exact hz hz0

/-- A local analytic logarithm of an analytic function nonzero at `z₀`. -/
theorem local_log {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = g z := by
  have h1 : g z₀ / g z₀ ∈ Complex.slitPlane := by
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  have hq : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg.div_const
  refine ⟨fun z => Complex.log (g z / g z₀) + Complex.log (g z₀),
    (hq.clog h1).add analyticAt_const, ?_⟩
  have hne : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ≠ 0 :=
    hq.continuousAt.eventually_ne (by rw [div_self h0]; exact one_ne_zero)
  filter_upwards [hne] with z hz
  rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log h0, div_mul_cancel₀ _ h0]

/-- `mk` of a finite (list) sum of analytic functions is the sum of the `mk`s. -/
theorem mk_list_sum {ι : Type*} (z₀ : ℂ) (l : List ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) z₀) :
    ∃ h : AnalyticAt ℂ (fun z => (l.map fun i => F i z).sum) z₀,
      (l.map fun i => mk z₀ (F i) (hF i).meromorphicAt).sum = mk z₀ _ h.meromorphicAt := by
  induction l with
  | nil => exact ⟨analyticAt_const, rfl⟩
  | cons i l ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨(hF i).add h, ?_⟩
    rw [List.map_cons, List.sum_cons, e, mk_add]
    rfl

/-- `mk` of a finite (finset) sum of analytic functions is the sum of the `mk`s. -/
theorem mk_finset_sum {ι : Type*} (z₀ : ℂ) (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) z₀) :
    ∃ h : AnalyticAt ℂ (fun z => ∑ i ∈ s, F i z) z₀,
      ∑ i ∈ s, mk z₀ (F i) (hF i).meromorphicAt = mk z₀ _ h.meromorphicAt := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨analyticAt_const, rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, e⟩ := ih
    have h' : AnalyticAt ℂ (fun z => ∑ i ∈ insert a s, F i z) z₀ := by
      simp only [Finset.sum_insert ha]; exact (hF a).add h
    refine ⟨h', ?_⟩
    rw [Finset.sum_insert ha, e, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Finset.sum_insert ha]

/-- The real part of a list sum. -/
theorem re_list_sum {ι : Type*} (l : List ι) (F : ι → ℂ) :
    (l.map F).sum.re = (l.map fun i => (F i).re).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.map_cons, List.sum_cons, Complex.add_re, ih]

/-- A germ whose derivative is the germ of an analytic function is itself analytic (it has an
analytic primitive on a disk, Morera, and differs from it by a constant). -/
theorem anG_of_deriv {z₀ : ℂ} (a : M z₀) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (ha : a′ = mk z₀ f hf.meromorphicAt) : a ∈ AnG z₀ := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨F, hF⟩ := hfr.differentiableOn.isExactOn_ball
  have hFd : DifferentiableOn ℂ F (Metric.ball z₀ r) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hFa : AnalyticAt ℂ F z₀ := hFd.analyticAt (Metric.ball_mem_nhds z₀ hr)
  have hder : (mk z₀ F hFa.meromorphicAt)′ = mk z₀ f hf.meromorphicAt := by
    rw [deriv_mk, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr)] with z hz
    exact (hF z hz).deriv
  obtain ⟨C, hC⟩ := constants z₀ (a - mk z₀ F hFa.meromorphicAt) (by
    rw [map_sub, ha, hder, sub_self])
  refine ⟨F + fun _ => C, hFa.add analyticAt_const, ?_⟩
  have e : a = mk z₀ F hFa.meromorphicAt + algebraMap ℂ (M z₀) C := by rw [hC]; ring
  rw [e]
  exact mk_add z₀ hFa.meromorphicAt (MeromorphicAt.const C z₀)

/-- Constant multiples of analytic germs are analytic. -/
theorem const_mul_mem {z₀ : ℂ} (c : ℂ) {a : M z₀} (ha : a ∈ AnG z₀) :
    algebraMap ℂ (M z₀) c * a ∈ AnG z₀ := by
  obtain ⟨f, hf, rfl⟩ := ha
  refine ⟨fun z => c * f z, analyticAt_const.mul hf, ?_⟩
  exact mk_mul z₀ (MeromorphicAt.const c z₀) hf.meromorphicAt

/-- At a point with branches, `v`'s germ is analytic when the antiderivative germ is. -/
theorem v_mem_AnG {z₀ : ℂ} {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (φ : Lvl n →+* M z₀) (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ)
    (hA : antiGerm z₀ φ c ℓ ρ ∈ AnG z₀) : φ c.v ∈ AnG z₀ := by
  have hl : (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum ∈ anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨cu, hcu, rfl⟩ := List.mem_map.1 hx
    rw [← map_ratCast (algebraMap ℂ (M z₀))]
    exact const_mul_mem _ (hℓ cu hcu).1
  have hr : (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum ∈
      anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hx
    exact (anSub z₀).sum_mem fun α hα => const_mul_mem _ (hρ rs hrs α hα).1
  have e : φ c.v = antiGerm z₀ φ c ℓ ρ -
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum -
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := by
    simp only [antiGerm]; ring
  rw [e]
  exact (anSub z₀).sub_mem ((anSub z₀).sub_mem hA hl) hr

/-- Integer multiples of `2π` near a point, read by a continuous function: locally constant. -/
theorem eventually_eq_of_two_pi {t : ℝ} {d : ℝ → ℝ} (hd : ContinuousAt d t)
    (h : ∀ᶠ s in 𝓝 t, ∃ n : ℤ, d s = n * (2 * Real.pi)) : ∀ᶠ s in 𝓝 t, d s = d t := by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  have hb : ∀ᶠ s in 𝓝 t, dist (d s) (d t) < 2 * Real.pi :=
    hd.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)
  filter_upwards [h, hb] with s ⟨n, hn⟩ hs
  rw [Real.dist_eq, hn, hm, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hs
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast
    by_contra hc
    push Not at hc
    nlinarith [Real.two_pi_pos]
  have h2 : n - m = 0 := by
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, hm, sub_eq_zero.1 h2]

/-- The integrand's germ at a real point where ADR 0026's conditions hold. -/
theorem integrand_real (e : Expr) {t : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    ∃ hF : AnalyticAt ℂ (cval (toK e)) t,
      e.eval (cSDom t).toExpLog (X (t : ℂ)) = mk (t : ℂ) (cval (toK e)) hF.meromorphicAt ∧
      cval (toK e) t = (realValAt t e : ℂ) := by
  have hloc := realLocal_of_conditions t hcond
  obtain ⟨hF, ev⟩ := sub_eval_real e t hloc e (Expr.mem_subterms.2 (Expr.mem_allSub_self e))
  exact ⟨hF, ev, (cval_toK_real t e hloc).2.self_of_nhds⟩

/-! ## The local step -/

/-- The local log data for a log argument: an analytic `L` at `t` whose `exp` is `p`, with
`log‖U‖ = Re L` near `t`. -/
def LogRep (t : ℝ) (p : M (t : ℂ)) (U : ℝ → ℂ) (L : ℂ → ℂ) : Prop :=
  ∃ hL : AnalyticAt ℂ L t, expAn (t : ℂ) (mk (t : ℂ) L hL.meromorphicAt) = p ∧
    ∀ᶠ s : ℝ in 𝓝 t, Real.log ‖U s‖ = (L s).re

/-- The local log data for a root-sum term: an analytic `P` at `t` whose `exp` is `p`, with the
real form's term differing from `Re(α·P)` by a constant near `t`. -/
def RootRep (t : ℝ) (p : M (t : ℂ)) (S : ℝ → ℂ) (θ : ℝ → ℝ) (α : ℂ) (P : ℂ → ℂ) : Prop :=
  ∃ hP : AnalyticAt ℂ P t, expAn (t : ℂ) (mk (t : ℂ) P hP.meromorphicAt) = p ∧
    ∀ᶠ s : ℝ in 𝓝 t, α.re * Real.log ‖S s‖ - α.im * θ s - (α * P s).re =
      α.re * Real.log ‖S t‖ - α.im * θ t - (α * P t).re

theorem logRep_exists {t : ℝ} {p : M (t : ℂ)} {U : ℝ → ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g t)
    (hp : p = mk (t : ℂ) g hg.meromorphicAt) (hU : ∀ᶠ s : ℝ in 𝓝 t, U s = g s) (hU0 : U t ≠ 0) :
    ∃ L, LogRep t p U L := by
  have hg0 : g t ≠ 0 := by rw [← hU.self_of_nhds]; exact hU0
  obtain ⟨L, hL, hexp⟩ := local_log hg hg0
  refine ⟨L, hL, ?_, ?_⟩
  · rw [expAn_mk hL, hp, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hexp] with z hz
    exact hz
  · filter_upwards [hU, ev_real hexp] with s h1 h2
    rw [h1, ← h2, Complex.norm_exp, Real.log_exp]

theorem rootRep_exists {t : ℝ} {p : M (t : ℂ)} {S : ℝ → ℂ} {θ : ℝ → ℝ} (α : ℂ) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g t) (hp : p = mk (t : ℂ) g hg.meromorphicAt)
    (hS : ∀ᶠ s : ℝ in 𝓝 t, S s = g s) (hS0 : S t ≠ 0)
    (hθ : α.im ≠ 0 → ContinuousAt θ t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S s = (‖S s‖ : ℂ) * Complex.exp (θ s * Complex.I)) :
    ∃ P, RootRep t p S θ α P := by
  have hg0 : g t ≠ 0 := by rw [← hS.self_of_nhds]; exact hS0
  obtain ⟨P, hP, hexp⟩ := local_log hg hg0
  refine ⟨P, hP, ?_, ?_⟩
  · rw [expAn_mk hP, hp, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hexp] with z hz
    exact hz
  -- `log‖S‖ = Re P` near `t`
  have hre : ∀ᶠ s : ℝ in 𝓝 t, Real.log ‖S s‖ = (P s).re := by
    filter_upwards [hS, ev_real hexp] with s h1 h2
    rw [h1, ← h2, Complex.norm_exp, Real.log_exp]
  have hmul : ∀ s : ℝ, (α * P s).re = α.re * (P s).re - α.im * (P s).im := fun s => by
    simp [Complex.mul_re]
  by_cases him : α.im = 0
  · filter_upwards [hre] with s hs
    rw [hs, hre.self_of_nhds, hmul, hmul, him]; ring
  · obtain ⟨hθc, hθe⟩ := hθ him
    -- `θ − Im P` is a multiple of `2π` near `t`, hence constant
    have hd : ∀ᶠ s : ℝ in 𝓝 t, ∃ n : ℤ, θ s - (P s).im = n * (2 * Real.pi) := by
      filter_upwards [hS, ev_real hexp, hθe] with s h1 h2 h3
      have hSe : S s = Complex.exp (P s) := by rw [h1, ← h2]
      have hn : ‖S s‖ ≠ 0 := by rw [hSe, Complex.norm_exp]; exact (Real.exp_pos _).ne'
      have hnC : (‖S s‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      have h4 : Complex.exp (θ s * Complex.I) = Complex.exp ((P s).im * Complex.I) := by
        have h5 : (‖S s‖ : ℂ) * Complex.exp (θ s * Complex.I) =
            (‖S s‖ : ℂ) * Complex.exp ((P s).im * Complex.I) := by
          rw [← h3, hSe, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          exact (Complex.re_add_im (P s)).symm
        exact mul_left_cancel₀ hnC h5
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn'
      simp at this
      linarith
    have hcont : ContinuousAt (fun s : ℝ => θ s - (P s).im) t :=
      hθc.sub (Complex.continuous_im.continuousAt.comp
        (hP.continuousAt.comp Complex.continuous_ofReal.continuousAt))
    filter_upwards [hre, eventually_eq_of_two_pi hcont hd] with s hs hds
    rw [hs, hre.self_of_nhds, hmul, hmul]
    linear_combination (-α.im) * hds

/-- **The local step.** At a real `t` with ADR 0026's conditions, the run's map `φ` there, and
representatives of `v`, the log arguments and the root-sum terms near `t` (values nonzero at `t`),
with continuous arguments near `t` for the non-real roots: the real form has derivative the real
integrand at `t`. -/
theorem realForm_hasDerivAt_at (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true) (t : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (φ : Lvl o.n →+* M (t : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom t).toExpLog (X (t : ℂ)) φ)
    (htop : φ o.top = e.eval (cSDom t).toExpLog (X (t : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rootArg (t : ℂ) φ rs α = mk (t : ℂ) g hg.meromorphicAt ∧
        ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  classical
  obtain ⟨gV, hgV, hVe, hVev⟩ := hV
  -- the chosen local logarithms, keyed by argument
  let Lf : Lvl o.n → ℂ → ℂ := fun a =>
    if h : ∃ L, LogRep t (φ a) (U a) L then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ L, LogRep t (φ a) (U a) L
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, LogRep t (φ cu.2) (U cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨g, hg, he, hev⟩ := hU cu hcu
    have h : ∃ L, LogRep t (φ cu.2) (U cu.2) L := logRep_exists hg he hev (hU0 cu hcu)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  let Pf : RootSumX o.n → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨g, hg, he, hev⟩ := hS rs hrs α hα
    have h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P :=
      rootRep_exists α hg he hev (hS0 rs hrs α hα) (hθ rs hrs α hα)
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  -- the branches they give
  let ℓ : Lvl o.n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumX o.n → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : LogBranches (t : ℂ) φ c ℓ := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : RootBranches (t : ℂ) φ c ρ := fun rs hrs α hα =>
    ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  -- the complex antiderivative near `t`
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumX o.n, ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z) t,
      ∑ α ∈ rootsC rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (rootsC rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ rootsC rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGerm (t : ℂ) φ c ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => ((cu.1 : ℚ) : M (t : ℂ)) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt := by
      refine List.map_congr_left fun cu _ => ?_
      rw [← map_ratCast (algebraMap ℂ (M (t : ℂ)))]
      exact mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGerm]
    rw [l1, l2, e1, e3, hVe, mk_add, mk_add]
    rfl
  -- its derivative is the integrand near `t`
  obtain ⟨hF, hev, hreal⟩ := integrand_real e hcond
  have hder : (antiGerm (t : ℂ) φ c ℓ ρ)′ = mk (t : ℂ) (cval (toK e)) hF.meromorphicAt := by
    rw [integral_germ_struct e o c hc (t : ℂ) _ φ hφ htop ℓ ρ hℓ hρ, hev]
  rw [hmk, deriv_mk, mk_eq_mk] at hder
  have hdt : deriv Gc t = cval (toK e) t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hF.continuousAt hder
  have hGd : HasDerivAt Gc (cval (toK e) t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (realValAt t e) t := by
    have := hGd.real_of_complex
    rwa [hreal, Complex.ofReal_re] at this
  -- the real form is `Re Gc` plus a constant near `t`
  let K : ℝ := (c.roots.map fun rs => ∑ α ∈ rootsC rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs, Real.log ‖U cu.2 s‖ = (Lf cu.2 s).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => (hLrep cu hcu).choose_spec.2
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsC rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realForm c V U S θ =ᶠ[𝓝 t] fun s => (Gc s).re + K := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realForm, Gc, K, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 s‖) =
        c.logs.map fun cu => (((cu.1 : ℚ) : ℂ) * Lf cu.2 s).re :=
      List.map_congr_left fun cu hcu => by
        rw [hl cu hcu, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    have er : (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s)) =
        c.roots.map fun rs => ∑ α ∈ rootsC rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact (hRe.add_const K).congr_of_eventuallyEq hEq

/-! ## A6b-S, A6b-R: the real form is an antiderivative on `J` -/

/-- **A6b-S (structure form).** For **any** certificate `c` that `checkTowerIntegral` accepts on the
run's tower and top value, an open `J ⊆ ℝ` where ADR 0026's conditions hold, any family of the
run's maps on `J` (each `IsRep` in `cSDom s`, reading the top value as `e`), and **any**
representatives `V`, `U`, `S` of `v`, the log arguments and the root-sum terms on `J` whose values
are nonzero on `J` (no excluded point in `J`), with continuous arguments `θ` on `J` of the terms
at non-real roots: the real form `G_ℝ` has derivative the real integrand at every point of `J`. -/
theorem realForm_hasDerivAt_struct (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  intro t ht
  have hJt : J ∈ 𝓝 t := hJ.mem_nhds ht
  refine realForm_hasDerivAt_at e o c hc t (hcond t ht) (φ t ht) (hφ t ht) (htop t ht) V U S θ
    (hV t ht) (fun cu hcu => hU cu hcu t ht) (fun cu hcu => hU0 cu hcu t ht)
    (fun rs hrs α hα => hS rs hrs α hα t ht) (fun rs hrs α hα => hS0 rs hrs α hα t ht)
    (fun rs hrs α hα him => ?_)
  obtain ⟨hθc, hθe⟩ := hθ rs hrs α hα him
  exact ⟨hθc.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => hθe s hs⟩

/-- **A6b-R (the headline).** If `integrateExpr e` answers `integral` with certificate `c`, then on
any open `J ⊆ ℝ` where ADR 0026's conditions hold, for any family of the run's maps on `J`, and any
representatives of `v`, the log arguments and the root-sum terms, nonzero on `J` (no excluded point
in `J`), with continuous arguments for the terms at non-real roots, the real form
`G_ℝ = Re v + Σ cᵢ·log|uᵢ| + Σ_rs Σ_α (Re α·log|S_α| − Im α·θ_α)` is an antiderivative of the real
integrand `t ↦ realValAt t e` on `J`. -/
theorem realForm_hasDerivAt (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  -- `hr` ties `c` to the run's answer (rule 9c); the proof needs only `hc` (A6b-S), as A5a's.
  have _ := hr
  exact realForm_hasDerivAt_struct e o c hc J hJ hcond φ hφ htop V U S θ hV hU hS hU0 hS0 hθ

/-! ## A6b-E: the representatives and continuous arguments exist -/

/-- Representatives are unique on `J`: two of them agree at every point of `J`. -/
theorem realRep_unique {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V V' : ℝ → ℂ}
    (hV : RealRep J p V) (hV' : RealRep J p V') : ∀ t ∈ J, V t = V' t := by
  intro t ht
  obtain ⟨g, hg, he, hev⟩ := hV t ht
  obtain ⟨g', hg', he', hev'⟩ := hV' t ht
  rw [hev.self_of_nhds, hev'.self_of_nhds]
  exact (eq_nhds_of_mk hg hg' (he.symm.trans he')).self_of_nhds

/-- A representative is continuous on `J`. -/
theorem RealRep.continuousOn {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V : ℝ → ℂ}
    (hV : RealRep J p V) : ContinuousOn V J := fun t ht => by
  obtain ⟨g, hg, -, hev⟩ := hV t ht
  have : ContinuousAt (fun s : ℝ => g s) t :=
    hg.continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact (this.congr (hev.mono fun s hs => hs.symm)).continuousWithinAt

/-- Where a germ has a local logarithm, a representative's value is nonzero. -/
theorem RealRep.ne_zero {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V : ℝ → ℂ}
    (hV : RealRep J p V) {t : ℝ} (ht : t ∈ J) (hb : ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = p t ht) :
    V t ≠ 0 := by
  obtain ⟨g, hg, he, hev⟩ := hV t ht
  obtain ⟨g', hg', h0, he'⟩ := (branch_exists_iff (t : ℂ) (p t ht)).1 hb
  rw [hev.self_of_nhds, (eq_nhds_of_mk hg hg' (he.symm.trans he')).self_of_nhds]
  exact h0

/-- **A6b-E (values of coherent germs).** A coherent family of analytic germs on an open `J` has a
representative: the germs' values glue to one function on `J` (A6a's D-C). -/
theorem realRep_exists (J : Set ℝ) (hJ : IsOpen J) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ))
    (hp : CohF J p) (han : ∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) : ∃ V, RealRep J p V := by
  classical
  let g : ∀ s : ℝ, s ∈ J → ℂ → ℂ := fun s hs => (han s hs).choose
  have hg : ∀ s (hs : s ∈ J), AnalyticAt ℂ (g s hs) s := fun s hs => (han s hs).choose_spec.choose
  have he : ∀ s (hs : s ∈ J), p s hs = mk (s : ℂ) (g s hs) (hg s hs).meromorphicAt :=
    fun s hs => (han s hs).choose_spec.choose_spec
  refine ⟨fun s => if hs : s ∈ J then g s hs s else 0, fun t ht => ⟨g t ht, hg t ht, he t ht, ?_⟩⟩
  obtain ⟨A, eA⟩ := hp t ht
  obtain ⟨hAt, eAt⟩ := eA.self_of_nhds ht
  -- `g t = A` on a punctured complex neighbourhood of `t`, and `g t` is analytic near `t`
  have h1 : g t ht =ᶠ[𝓝[≠] (t : ℂ)] A := (mk_eq_mk (t : ℂ) _ hAt).1 ((he t ht).symm.trans eAt)
  have h2 : ∀ᶠ z in 𝓝 (t : ℂ), (z ≠ (t : ℂ) → g t ht z = A z) ∧ AnalyticAt ℂ (g t ht) z :=
    (eventually_nhdsWithin_iff.1 h1).and (hg t ht).eventually_analyticAt
  have h3 : ∀ᶠ s : ℝ in 𝓝 t, ∀ᶠ z in 𝓝 (s : ℂ),
      (z ≠ (t : ℂ) → g t ht z = A z) ∧ AnalyticAt ℂ (g t ht) z :=
    ev_real h2.eventually_nhds
  filter_upwards [h3, eA, hJ.mem_nhds ht] with s hs eAs hsJ
  simp only [hsJ, ↓reduceDIte]
  by_cases hst : s = t
  · subst hst; rfl
  · have hst' : (s : ℂ) ≠ (t : ℂ) := fun h => hst (Complex.ofReal_injective h)
    obtain ⟨hAs, eAs⟩ := eAs hsJ
    have h4 : g s hsJ =ᶠ[𝓝[≠] (s : ℂ)] A := (mk_eq_mk (s : ℂ) _ hAs).1 ((he s hsJ).symm.trans eAs)
    have h5 : ∀ᶠ z in 𝓝 (s : ℂ), g t ht z = A z := by
      filter_upwards [hs, isOpen_ne.mem_nhds hst'] with z hz hzt
      exact hz.1 hzt
    have h6 : g s hsJ =ᶠ[𝓝[≠] (s : ℂ)] g t ht := by
      filter_upwards [h4, nhdsWithin_le_nhds h5] with z hz1 hz2
      rw [hz1, hz2]
    exact eq_of_punctured (s : ℂ) (hg s hsJ).continuousAt hs.self_of_nhds.2.continuousAt h6

/-- **A6b-E (continuous arguments).** A continuous function with no zero on an open convex `J` has a
continuous argument there (a lift through `exp : ℂ → ℂ∖{0}`, a covering map, from the simply
connected `J`). -/
theorem contArg_exists (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J) (S : ℝ → ℂ)
    (hS : ContinuousOn S J) (hS0 : ∀ t ∈ J, S t ≠ 0) : ∃ θ : ℝ → ℝ, ContArg J S θ := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun t ht => ht.elim⟩
  have : ContractibleSpace J := hJc.contractibleSpace hne
  have : LocallyPathConnectedSpace J := hJ.locallyPathConnectedSpace
  let f : C(J, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨S x, hS0 x x.2⟩, (continuousOn_iff_continuous_domRestrict.1 hS).subtype_mk _⟩
  obtain ⟨a₀⟩ := hne.to_subtype
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀
    (Complex.log (S a₀)) (Subtype.ext (Complex.exp_log (hS0 _ a₀.2)))
  refine ⟨fun t => if ht : t ∈ J then (F ⟨t, ht⟩).im else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : J.domRestrict (fun t => if ht : t ∈ J then (F ⟨t, ht⟩).im else 0) =
        fun x => (F x).im := by
      funext x; simp [Set.domRestrict, x.2]
    rw [this]; exact Complex.continuous_im.comp F.continuous
  · intro t ht
    have h1 : Complex.exp (F ⟨t, ht⟩) = S t := congrArg Subtype.val (congrFun hF ⟨t, ht⟩)
    simp only [ht, ↓reduceDIte]
    rw [← h1, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm

/-- **A6b-E (for the run).** On an open convex `J` where ADR 0026's conditions hold and every point
has branches (no excluded point in `J`), for any family of the run's maps, representatives of `v`,
of the log arguments and of the root-sum terms exist, nonzero on `J` where required, and so do
continuous arguments of every root-sum term. -/
theorem realForm_reps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (hfree : ∀ s (hs : s ∈ J), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ) :
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep J (fun s hs => φ s hs c.v) V ∧
      (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
        RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg J (S rs α) (θ rs α)) := by
  classical
  have hcoh := run_coherent e rc o h J hcond φ hφ
  -- `v` is analytic at every point of `J` (its derivative is, A5a-S)
  have hvA : ∀ s (hs : s ∈ J), φ s hs c.v ∈ AnG (s : ℂ) := fun s hs => by
    obtain ⟨ℓ, ρ, hℓ, hρ⟩ := hfree s hs
    obtain ⟨hF, hev, -⟩ := integrand_real e (hcond s hs)
    have hd := integral_germ_struct e o c hc (s : ℂ) _ (φ s hs) (hφ s hs) (htop s hs) ℓ ρ hℓ hρ
    rw [hev] at hd
    exact v_mem_AnG c (φ s hs) ℓ ρ hℓ hρ (anG_of_deriv _ hF hd)
  -- the branch points: analytic germs
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J), φ s hs cu.2 ∈ AnG (s : ℂ) := fun cu hcu s hs => by
    obtain ⟨ℓ, ρ, hℓ, -⟩ := hfree s hs
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 ⟨_, (hℓ cu hcu).1, (hℓ cu hcu).2⟩
    exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s (hs : s ∈ J),
      rootArg (s : ℂ) (φ s hs) rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨ℓ, ρ, -, hρ⟩ := hfree s hs
    obtain ⟨g, hg, -, he⟩ :=
      (branch_exists_iff (s : ℂ) _).1 ⟨_, (hρ rs hrs α hα).1, (hρ rs hrs α hα).2⟩
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists J hJ _ (hcoh c.v) hvA
  let U : Lvl o.n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep J (fun s hs => φ s hs a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep J (fun s hs => φ s hs cu.2) U' :=
      realRep_exists J hJ _ (hcoh cu.2) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumX o.n → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) S' then h.choose
    else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α) := fun rs hrs α hα => by
    have h : ∃ S', RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) S' :=
      realRep_exists J hJ _ (rootArg_coherent J φ hcoh rs α) (hrootA rs hrs α hα)
    simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0 := fun cu hcu s hs => by
    obtain ⟨ℓ, ρ, hℓ, -⟩ := hfree s hs
    exact (hU cu hcu).ne_zero hs ⟨_, (hℓ cu hcu).1, (hℓ cu hcu).2⟩
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0 := fun rs hrs α hα s hs => by
    obtain ⟨ℓ, ρ, -, hρ⟩ := hfree s hs
    exact (hS rs hrs α hα).ne_zero hs ⟨_, (hρ rs hrs α hα).1, (hρ rs hrs α hα).2⟩
  let θ : RootSumX o.n → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg J (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg J (S rs α) (θ rs α) := fun rs hrs α hα => by
    have h : ∃ θ', ContArg J (S rs α) θ' :=
      contArg_exists J hJ hJc _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
    simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩

/-! ## A6b-NV: non-vacuity from one real point -/

/-- **A6b-NV.** If `integrateExpr e` answers `integral` and ADR 0026's conditions hold at a real
`r`, then every neighbourhood of `r` contains an open interval `(a, b)` on which **every**
hypothesis of A6b-R is met (the conditions, a family of the run's maps, representatives nonzero
where required, continuous arguments) and its conclusion holds: the real form is an
antiderivative of the real integrand on `(a, b)`. -/
theorem realForm_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧
      (∀ s ∈ Set.Ioo a b, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : ∀ s : ℝ, s ∈ Set.Ioo a b → (Lvl o.n →+* M (s : ℂ)),
        (∀ s (hs : s ∈ Set.Ioo a b),
          IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
        (∀ s (hs : s ∈ Set.Ioo a b), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
        ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
          (θ : RootSumX o.n → ℂ → ℝ → ℝ),
          RealRep (Set.Ioo a b) (fun s hs => φ s hs c.v) V ∧
          (∀ cu ∈ c.logs, RealRep (Set.Ioo a b) (fun s hs => φ s hs cu.2) (U cu.2)) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
            RealRep (Set.Ioo a b) (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
          (∀ cu ∈ c.logs, ∀ s ∈ Set.Ioo a b, U cu.2 s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.Ioo a b, S rs α s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧
          ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  classical
  -- the run's maps on the interior of the conditions' set (as A6a's A6-NVR)
  let I : Set ℝ := interior {t | ∀ cd ∈ e.conditions, cd.RealHoldsAt t}
  have hI : IsOpen I := isOpen_interior
  have hrI : r ∈ I := mem_interior_iff_mem_nhds.2 (conditions_eventually e hcond)
  have hcI : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => interior_subset hs
  have hex : ∀ s (hs : s ∈ I), ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.1
  let φI : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)) := fun s hs => (hex s hs).choose
  have hφI : ∀ s (hs : s ∈ I),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φI s hs) :=
    fun s hs => (hex s hs).choose_spec.1
  have htI : ∀ s (hs : s ∈ I), φI s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (hex s hs).choose_spec.2
  -- a punctured neighbourhood of `r` where every point has branches (A6-NV)
  have hev := run_branches_exist e rc o h c hc I hI hcI φI hφI hrI
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let η : ℝ := min δ ε / 2
  have hη : 0 < η := by positivity
  have hηδ : η < δ := by have := min_le_left δ ε; simp only [η]; linarith
  have hηε : η < ε := by have := min_le_right δ ε; simp only [η]; linarith
  have hgood : ∀ s ∈ Set.Ioo (r + η / 2) (r + η), ∃ hs : s ∈ I,
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) (φI s hs) c ℓ ∧ RootBranches (s : ℂ) (φI s hs) c ρ := by
    intro s ⟨h1, h2⟩
    refine hball ?_ ?_
    · rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    · intro hsr; rw [hsr] at h1; linarith
  have hJI : ∀ s ∈ Set.Ioo (r + η / 2) (r + η), s ∈ I := fun s hs => (hgood s hs).1
  let J := Set.Ioo (r + η / 2) (r + η)
  let φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)) := fun s hs => φI s (hJI s hs)
  have hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs) :=
    fun s hs => hφI s (hJI s hs)
  have htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => htI s (hJI s hs)
  have hcJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => hcI s (hJI s hs)
  have hfree : ∀ s (hs : s ∈ J), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ :=
    fun s hs => (hgood s hs).2
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ :=
    realForm_reps_exist e rc o h c hc J isOpen_Ioo (convex_Ioo _ _) hcJ φ hφ htop hfree
  refine ⟨r + η / 2, r + η, by linarith, by linarith, by linarith, hcJ, φ, hφ, htop,
    V, U, S, θ, hV, hU, hS, hU0, hS0, hθ, ?_⟩
  exact realForm_hasDerivAt e rc o h c hc hr J isOpen_Ioo hcJ φ hφ htop V U S θ hV hU hS hU0 hS0
    (fun rs hrs α hα _ => hθ rs hrs α hα)


/-! ## Uniqueness and realness -/

/-- **A6b-U (the A6a handover note's item 3).** The `IsRep` map at a real point where ADR 0026's
conditions hold is unique: a ring hom out of `Lvl n` is fixed by its values on the generators
(`ringHom_eq_of_adjoin`, `Lvl.adjoin_gens`), and `run_gens` fixes those. (ADR 0050 review L-6; the
reviewer's proof.) -/
theorem isRep_unique (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) (φ ψ : Lvl o.n →+* M (r : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ)
    (hψ : IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) ψ) : φ = ψ := by
  obtain ⟨g, hg⟩ := run_gens e rc o h
  apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens o.n)
  · intro q; simp
  · rintro s ⟨i, rfl⟩
    obtain ⟨_, e1⟩ := hg i r hcond φ hφ
    obtain ⟨_, e2⟩ := hg i r hcond ψ hψ
    rw [e1, e2]

/-- **A6b-U′.** Representatives of a tower element taken for two families of the run's maps agree
on `J`: `G_ℝ` does not depend on the family (for the same arguments `θ`). (ADR 0050 review L-6;
the reviewer's proof.) -/
theorem realRep_family_indep (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (J : Set ℝ) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ ψ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (hψ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (ψ s hs))
    (a : Lvl o.n) (V V' : ℝ → ℂ) (hV : RealRep J (fun s hs => φ s hs a) V)
    (hV' : RealRep J (fun s hs => ψ s hs a) V') : ∀ t ∈ J, V t = V' t := by
  have hfam : (fun s hs => ψ s hs a) = (fun s hs => φ s hs a) := by
    funext s hs; rw [isRep_unique e rc o h s (hcond s hs) (φ s hs) (ψ s hs) (hφ s hs) (hψ s hs)]
  rw [hfam] at hV'
  exact realRep_unique hV hV'

/-- The germs at `r` with a meromorphic representative real on a punctured real neighbourhood. -/
def RealGerm (r : ℝ) (m : M (r : ℂ)) : Prop :=
  ∃ g : ℂ → ℂ, ∃ hg : MeromorphicAt g r, m = mk (r : ℂ) g hg ∧ ∀ᶠ s : ℝ in 𝓝[≠] r, (g s).im = 0

/-- Real germs at `r`, pulled back along a ring hom, form a subfield. -/
def realSub {n : ℕ} (r : ℝ) (φ : Lvl n →+* M (r : ℂ)) : Subfield (Lvl n) where
  carrier := {a | RealGerm r (φ a)}
  zero_mem' := ⟨fun _ => 0, MeromorphicAt.const 0 _, by simp; rfl, by simp⟩
  one_mem' := ⟨fun _ => 1, MeromorphicAt.const 1 _, by simp; rfl, by simp⟩
  add_mem' := fun {a b} ⟨f, hf, ef, rf⟩ ⟨g, hg, eg, rg⟩ =>
    ⟨f + g, hf.add hg, by simp only [map_add, ef, eg, mk_add],
      by filter_upwards [rf, rg] with s h1 h2; simp [h1, h2]⟩
  mul_mem' := fun {a b} ⟨f, hf, ef, rf⟩ ⟨g, hg, eg, rg⟩ =>
    ⟨f * g, hf.mul hg, by simp only [map_mul, ef, eg, mk_mul],
      by filter_upwards [rf, rg] with s h1 h2; simp [Complex.mul_im, h1, h2]⟩
  neg_mem' := fun {a} ⟨f, hf, ef, rf⟩ =>
    ⟨-f, hf.neg, by simp only [map_neg, ef, mk_neg],
      by filter_upwards [rf] with s h1; simp [h1]⟩
  inv_mem' := fun a ⟨f, hf, ef, rf⟩ =>
    ⟨f⁻¹, hf.inv, by simp only [map_inv₀, ef, mk_inv'],
      by filter_upwards [rf] with s h1; simp [Complex.inv_im, h1]⟩

/-- **The run's generators read as real functions.** At a real `r` with ADR 0026's conditions,
every map with `IsRep` reads each generator as the germ of a function real on a real
neighbourhood of `r` (`id`, or `cval (toK sub)`, which is `realValAt · sub` there:
`cval_toK_real`). The proof is `run_gens`' with that clause added. -/
theorem run_gens_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (i : Fin (o.n + 1))
    (r : ℝ) (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) (φ : Lvl o.n →+* M (r : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ) :
    RealGerm r (φ (Lvl.gens o.n i)) := by
  obtain ⟨s, hw, -, -, v, -, rfl⟩ := repOf_ok h
  have hgi : GenInv s := walk_induction' GenInv GenInv.init (fun _ _ _ _ hv h => h.visit hv) hw
  have hpos : PosInv e.subterms s :=
    walk_induction' (PosInv e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
      (fun _ _ _ hn hv h => h.visit hn hv) hw
  have hloc := realLocal_of_conditions r hcond
  by_cases hi : i = 0
  · subst hi
    refine ⟨id, analyticAt_id.meromorphicAt, ?_, Eventually.of_forall fun s => by simp⟩
    rw [Lvl.gens_zero]; exact hφ.2.1
  · obtain ⟨p, hp⟩ := hgi i hi
    have hlt : p < e.subterms.length := hpos.2 _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
    have hmem : e.subterms.getD p .x ∈ e.subterms := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hA, ev⟩ := sub_eval_real e r hloc _ hmem
    obtain ⟨-, hre⟩ := cval_toK_real r _ (realLocal_sub hloc hmem)
    refine ⟨_, hA.meromorphicAt, (hφ.2.2 _ hp).trans ev, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hre] with s hs
    rw [hs]; simp

/-- **A6b-Re (the lead's Q5 answer).** A representative of any tower element read by the run's
maps is real on `J`. So `Re V = V` in `G_ℝ` (D-G takes `Re` regardless). -/
theorem realRep_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (J : Set ℝ) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (a : Lvl o.n) (V : ℝ → ℂ) (hV : RealRep J (fun s hs => φ s hs a) V) :
    ∀ t ∈ J, (V t).im = 0 := by
  intro t ht
  obtain ⟨g, hg, he, hev⟩ := hV t ht
  have hreal : RealGerm t (φ t ht a) :=
    Lvl.mem_of_gens (realSub t (φ t ht)) (fun i => run_gens_real e rc o h i t (hcond t ht)
      (φ t ht) (hφ t ht)) a
  obtain ⟨g', hg', he', hr'⟩ := hreal
  have h1 : g =ᶠ[𝓝[≠] (t : ℂ)] g' := (mk_eq_mk (t : ℂ) _ _).1 (he.symm.trans he')
  have h2 : ∀ᶠ s : ℝ in 𝓝[≠] t, (g s).im = 0 := by
    filter_upwards [hr', (tendsto_ofReal_punct t).eventually h1] with s hs1 hs2
    rw [hs2, hs1]
  have hc : ContinuousAt (fun s : ℝ => (g s).im) t :=
    Complex.continuous_im.continuousAt.comp (hg.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  rw [hev.self_of_nhds]
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h2.mono fun s hs => hs.symm))

end Risch.Analytic.A6b
