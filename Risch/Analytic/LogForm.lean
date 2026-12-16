import Risch.Analytic.Coverage2

/-!
# ADR 0069 stage A6e-1: a log form along an interval (D-L, A6e-C, A6e-CE)

A log form `V + Σ cᵢ·log Uᵢ` along an open preconnected `J ⊆ ℝ`, generically: AC-2a's argument
(`Coverage2.lean`'s `algAnti_core`, `algLogs_core`) with its data replaced by any `V` and any list of log terms
`(cᵢ, Uᵢ)` whose identity `g = V′ + Σ cᵢ·Uᵢ′/Uᵢ` holds near every point of `J`.

* **D-L** (`LTerms`, `exclLF`, `ContLogLF`, `antiLF`, `jumpLF`).
* **A6e-C** `logForm_along`: the excluded set is closed and discrete in `J`; some `F` is an antiderivative of `g` on
  all of `J`; for any continuous logarithms, `F − antiLF` is locally constant off the excluded set with changes in
  `jumpLF`.
* **A6e-CE** `contLogLF_exists`: continuous logarithms exist (non-vacuity).

Definitions and statements signed off by the lead (ADR 0069 §18.11, 2026-12-15).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.AC2

/-! ## D-L: a log form along `J` -/

/-- **D-LT.** Log terms `(c, U)`: a coefficient and a function. -/
abbrev LTerms := List (ℂ × (ℂ → ℂ))

/-- **D-LZ.** The excluded set: points of `J` where `V` or a log argument is not analytic, or a log argument
vanishes. -/
def exclLF (V : ℂ → ℂ) (T : LTerms) (J : Set ℝ) : Set ℝ :=
  {t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0}

/-- **D-LL.** Continuous logarithms along `J \ Z` of the log arguments, keyed by position. -/
def ContLogLF (T : LTerms) (J Z : Set ℝ) (ℓ : ℕ → ℝ → ℂ) : Prop :=
  ∀ i < T.length, ContinuousOn (ℓ i) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = (T.getD i (0, 0)).2 t

/-- **D-LA.** The log form along `J`: `V(t) + Σᵢ cᵢ·ℓᵢ(t)`. -/
def antiLF (V : ℂ → ℂ) (T : LTerms) (ℓ : ℕ → ℝ → ℂ) (t : ℝ) : ℂ :=
  V t + ∑ i ∈ Finset.range T.length, (T.getD i (0, 0)).1 * ℓ i t

/-- **D-LΛ.** The jump lattice `2πi·Σ ℤ·cᵢ`. -/
def jumpLF (T : LTerms) : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1}

/-! ## Helpers -/

theorem getD_mem {T : LTerms} {i : ℕ} (hi : i < T.length) : T.getD i (0, 0) ∈ T := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- A list sum as a sum over positions. -/
theorem list_sum_range {β : Type*} [AddCommMonoid β] (T : LTerms) (f : ℂ × (ℂ → ℂ) → β) :
    (T.map f).sum = ∑ i ∈ Finset.range T.length, f (T.getD i (0, 0)) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact add_comm _ _

theorem mem_jumpLF {T : LTerms} (k : ℕ → ℤ) :
    2 * Real.pi * Complex.I * ∑ i ∈ Finset.range T.length, (k i : ℂ) * (T.getD i (0, 0)).1 ∈ jumpLF T := by
  rw [Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun i hi => ?_
  have hgen : 2 * Real.pi * Complex.I * (T.getD i (0, 0)).1 ∈ jumpLF T :=
    AddSubgroup.subset_closure ⟨_, getD_mem (Finset.mem_range.1 hi), rfl⟩
  have := AddSubgroup.zsmul_mem _ hgen (k i)
  rw [zsmul_eq_mul] at this
  convert this using 1
  ring

/-- Outside the excluded set, `V` and every log argument are analytic, and the log arguments nonzero. -/
theorem not_exclLF {V : ℂ → ℂ} {T : LTerms} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (htZ : t ∉ exclLF V T J) :
    AnalyticAt ℂ V t ∧ ∀ cu ∈ T, AnalyticAt ℂ cu.2 t ∧ cu.2 t ≠ 0 := by
  refine ⟨not_not.1 fun h => htZ ⟨ht, Or.inl h⟩, fun cu hcu =>
    ⟨not_not.1 fun h => htZ ⟨ht, Or.inr ⟨cu, hcu, Or.inl h⟩⟩, fun h => htZ ⟨ht, Or.inr ⟨cu, hcu, Or.inr h⟩⟩⟩⟩

/-- `J \ exclLF V T J` is open in an open `J` (its conditions are open). -/
theorem isOpen_diff_exclLF {J : Set ℝ} (hJo : IsOpen J) (V : ℂ → ℂ) (T : LTerms) :
    IsOpen (J \ exclLF V T J) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨htJ, htZ⟩
  obtain ⟨hV, hU⟩ := not_exclLF htJ htZ
  have hreal : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f t → ∀ᶠ s : ℝ in 𝓝 t, AnalyticAt ℂ f s := fun h =>
    Complex.continuous_ofReal.continuousAt.eventually h.eventually_analyticAt
  have h1 := hreal hV
  have h2 : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ T.toFinset, AnalyticAt ℂ cu.2 s ∧ cu.2 s ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun cu hcu => by
      obtain ⟨ha, h0⟩ := hU cu (List.mem_toFinset.1 hcu)
      exact (hreal ha).and
        ((ha.continuousAt.comp Complex.continuous_ofReal.continuousAt).eventually_ne h0)
  filter_upwards [hJo.mem_nhds htJ, h1, h2] with s hsJ hs1 hs2
  refine ⟨hsJ, fun ⟨_, h⟩ => ?_⟩
  rcases h with h | ⟨cu, hcu, h | h⟩
  · exact h hs1
  · exact h (hs2 cu (List.mem_toFinset.2 hcu)).1
  · exact (hs2 cu (List.mem_toFinset.2 hcu)).2 h

/-! ## A6e-C: the generic core -/

/-- **A6e-C (the generic core; AC-2a's argument).** For `g` analytic, `V` and the log arguments meromorphic and not
identically zero at every point of an open preconnected `J`, with `g = V′ + Σ cᵢ·Uᵢ′/Uᵢ` near every point (punctured):
the excluded set is closed and discrete in `J`, some `F` is an antiderivative of `g` on all of `J`, and for any
continuous logarithms, `F − (V + Σ cᵢ·ℓᵢ)` is locally constant on `J \ Z` with changes in `jumpLF T`. -/
theorem logForm_along {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {g V : ℂ → ℂ} {T : LTerms}
    (hg : ∀ t ∈ J, AnalyticAt ℂ g t) (hV : ∀ t ∈ J, MeromorphicAt V t)
    (hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)
    (hid : ∀ t ∈ J, g =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum) :
    let Z := exclLF V T J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
      ∀ ℓ, ContLogLF T J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T := by
  classical
  intro Z
  set n := T.length
  set c : ℕ → ℂ := fun i => (T.getD i (0, 0)).1 with hc
  set U : ℕ → ℂ → ℂ := fun i => (T.getD i (0, 0)).2 with hUdef
  have hmem : ∀ i ∈ Finset.range n, T.getD i (0, 0) ∈ T := fun i hi => getD_mem (Finset.mem_range.1 hi)
  have hid' : ∀ t ∈ J, g =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + ∑ i ∈ Finset.range n, c i * logDeriv (U i) z :=
    fun t ht => (hid t ht).trans (Eventually.of_forall fun z => by
      simp only [list_sum_range T (fun cu => cu.1 * logDeriv cu.2 z), c, U, n])
  -- `Z` is closed and discrete in `J`
  have hZd : ∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z := by
    intro x hx
    have h1 : ∀ᶠ w in 𝓝[≠] (x : ℂ), AnalyticAt ℂ V w := (hV x hx).eventually_analyticAt
    have h2 : ∀ᶠ w in 𝓝[≠] (x : ℂ), ∀ cu ∈ T.toFinset, AnalyticAt ℂ cu.2 w ∧ cu.2 w ≠ 0 :=
      (Filter.eventually_all_finset _).2 fun cu hcu => by
        obtain ⟨hm, ho⟩ := hU cu (List.mem_toFinset.1 hcu) x hx
        exact hm.eventually_analyticAt.and ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).1 ho)
    filter_upwards [A6c.ev_real_punct (h1.and h2)] with s ⟨hs1, hs2⟩ hsZ
    obtain ⟨-, h0⟩ := hsZ
    rcases h0 with h0 | ⟨cu, hcu, h0 | h0⟩
    · exact h0 hs1
    · exact h0 (hs2 cu (List.mem_toFinset.2 hcu)).1
    · exact (hs2 cu (List.mem_toFinset.2 hcu)).2 h0
  refine ⟨hZd, ?_⟩
  -- the antiderivative, by the FTC
  have hgc : ContinuousOn (fun t : ℝ => g t) J := fun t ht =>
    ((hg t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hoc : J.OrdConnected := hJc.ordConnected
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℂ, ∀ t ∈ J, HasDerivAt F (g t) t := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨t₀, ht₀⟩
    · exact ⟨0, fun t ht => by rw [hJe] at ht; exact absurd ht (Set.notMem_empty t)⟩
    · exact ⟨fun u => ∫ x in t₀..u, g x, fun t ht =>
        intervalIntegral.integral_hasDerivAt_right
          ((hgc.mono (hoc.uIcc_subset ht₀ ht)).intervalIntegrable)
          (hgc.stronglyMeasurableAtFilter hJo t ht) (hgc.continuousAt (hJo.mem_nhds ht))⟩
  refine ⟨F, hFd, fun ℓ hℓ => ?_⟩
  have hℓ' : ∀ i ∈ Finset.range n, ContinuousOn (ℓ i) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = U i t :=
    fun i hi => hℓ i (Finset.mem_range.1 hi)
  have hS : IsOpen (J \ Z) := isOpen_diff_exclLF hJo V T
  have hR : antiLF V T ℓ = fun t : ℝ => V t + ∑ i ∈ Finset.range n, c i * ℓ i t := rfl
  -- `antiLF` is an antiderivative off `Z`
  have hRd : ∀ t ∈ J \ Z, HasDerivAt (antiLF V T ℓ) (g t) t := by
    rintro t ⟨htJ, htZ⟩
    obtain ⟨hVA, hUA⟩ := not_exclLF htJ htZ
    have hUA' : ∀ i ∈ Finset.range n, AnalyticAt ℂ (U i) t ∧ U i t ≠ 0 := fun i hi => hUA _ (hmem i hi)
    have hd : HasDerivAt (antiLF V T ℓ) (deriv V t +
        ∑ i ∈ Finset.range n, c i * (deriv (U i) t / U i t)) t := by
      rw [hR]
      refine hVA.differentiableAt.hasDerivAt.comp_ofReal.add (HasDerivAt.fun_sum fun i hi => ?_)
      refine HasDerivAt.const_mul _ ?_
      exact contLog_hasDerivAt (hS.mem_nhds ⟨htJ, htZ⟩) (hUA' i hi).1 (hUA' i hi).2 (hℓ' i hi).1 (hℓ' i hi).2
    convert hd using 1
    have hcont : ContinuousAt (fun w => deriv V w + ∑ i ∈ Finset.range n, c i * logDeriv (U i) w) (t : ℂ) := by
      refine hVA.deriv.continuousAt.add ?_
      refine tendsto_finsetSum _ fun i hi => (continuousAt_const.mul ?_).tendsto
      exact ((hUA' i hi).1.deriv.div (hUA' i hi).1 (hUA' i hi).2).continuousAt
    rw [AC1.eq_of_punctured (hg t htJ).continuousAt hcont (hid' t htJ)]
    simp only [logDeriv_apply]
  -- the jumps
  have hjump : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℂ, Filter.Tendsto (antiLF V T ℓ) (𝓝[<] z) (𝓝 Lm) ∧
      Filter.Tendsto (antiLF V T ℓ) (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ jumpLF T := by
    intro z hzJ _
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
      ((eventually_nhdsWithin_iff.1 (hZd z hzJ)).and (hJo.mem_nhds hzJ))
    have hside : ∀ y, y ≠ z → dist y z < ε → y ∈ J \ Z := fun y hyz hd =>
      ⟨(hεP hd).2, (hεP hd).1 hyz⟩
    have hl : Set.Ioo (z - ε) z ⊆ J \ Z := fun y hy =>
      hside y hy.2.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hr : Set.Ioo z (z + ε) ⊆ J \ Z := fun y hy =>
      hside y hy.1.ne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    obtain ⟨Lm, Lp, h1, h2, k, hk⟩ := cross_complex (Finset.range n) c (hg z hzJ) (hV z hzJ)
      (fun i hi => hU _ (hmem i hi) z hzJ) (hid' z hzJ) (fun t => V t) (Eventually.of_forall fun _ => rfl)
      ℓ (show z - ε < z by linarith) (show z < z + ε by linarith)
      (fun i hi => ⟨(hℓ' i hi).1.mono hl, fun t ht => (hℓ' i hi).2 t (hl ht)⟩)
      (fun i hi => ⟨(hℓ' i hi).1.mono hr, fun t ht => (hℓ' i hi).2 t (hr ht)⟩)
    refine ⟨Lm, Lp, hR ▸ h1, hR ▸ h2, ?_⟩
    rw [hk]
    exact mem_jumpLF (fun i => k i)
  exact cross_globalC hJo hJc hFd hZd hRd (jumpLF T) hjump

/-! ## A6e-CE: non-vacuity -/

/-- **A6e-CE (non-vacuity).** On an open `J`, continuous logarithms of the log arguments exist off the excluded
set. -/
theorem contLogLF_exists {J : Set ℝ} (hJo : IsOpen J) (V : ℂ → ℂ) (T : LTerms) :
    ∃ ℓ, ContLogLF T J (exclLF V T J) ℓ := by
  classical
  set Z := exclLF V T J
  have hS : IsOpen (J \ Z) := isOpen_diff_exclLF hJo V T
  have hex : ∀ i : ℕ, ∃ ℓ' : ℝ → ℂ, i < T.length →
      ContinuousOn ℓ' (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ' t) = (T.getD i (0, 0)).2 t := by
    intro i
    by_cases hi : i < T.length
    · set u := (T.getD i (0, 0)).2
      have hU : ∀ t ∈ J \ Z, AnalyticAt ℂ u t ∧ u t ≠ 0 := fun t ht =>
        (not_exclLF ht.1 ht.2).2 _ (getD_mem hi)
      have hc : ContinuousOn (fun s : ℝ => u s) (J \ Z) := fun t ht =>
        ((hU t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      have h0 : ∀ t ∈ J \ Z, u t ≠ 0 := fun t ht => (hU t ht).2
      obtain ⟨θ, hθc, hθ⟩ := A6c.contArg_exists_open (J \ Z) hS _ hc h0
      refine ⟨fun t => (Real.log ‖u t‖ : ℂ) + θ t * Complex.I, fun _ => ⟨?_, fun t ht => ?_⟩⟩
      · refine ContinuousOn.add ?_ ?_
        · exact Complex.continuous_ofReal.comp_continuousOn
            ((continuous_norm.comp_continuousOn hc).log fun t ht => norm_ne_zero_iff.2 (h0 t ht))
        · exact (Complex.continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const
      · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 t ht))]
        exact (hθ t ht).symm
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose ℓ hℓ using hex
  exact ⟨ℓ, fun i hi => hℓ i hi⟩

end Risch.Analytic.A6e
