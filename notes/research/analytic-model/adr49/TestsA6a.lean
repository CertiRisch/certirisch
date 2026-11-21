
/-! # ADR 0049 (stage A6a): tests, negative controls (rule 9) and path tests

Appended to `DraftA6a.lean` (no `import` line, as the mutation harness requires).

* **Negative controls first** (rule 9; the scoping report's list):
  - `not_coh_jump`: a family whose readings jump at `0` is not coherent (D-C is not vacuous, and
    A6-G's "fixed `g`" hypothesis is needed);
  - `excluded_meets_I`: a checked certificate (with a cancelling pair `log x − log x`) whose
    excluded set meets `I = ℝ` at `0` (A6-Z's set can be a proper subset: the crossing is real);
  - `one_not_mem_periods`: the periods of `∫ 1/x`'s certificate are not everything;
  - `integrateC_zero_fails`: A6-C's conclusion is false at `0`, where the conditions fail;
  - (v2) `not_coh_iso` (review M-1): the germ `1` at `0`, `0` elsewhere, passes the punctured form
    of D-C (`iso_punct`) and is not coherent;
  - (v2) `k1_false`, `k1_mutant_false` (review L-2): A6-C without `G`'s conditions is false.
* **Honest controls and path tests:** `coh_X`, `path_inv_x_a6` (the run on `1/x`, through
  A6-G/Z/NV), `branch_change_nonzero` (A6-B's period reached), `path_integrateC_far` (A6-C at
  `r = 100`, outside every certified interval around `2`).
-/

noncomputable section

namespace Risch.Analytic.TestsA6a

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
  Risch.Const
open scoped Differential
open Filter Topology

/-! ## D-C sanity -/

/-- **Honest control:** `X` (the germ of `id`) is coherent on `ℝ`. -/
theorem coh_X : CohF Set.univ fun s _ => X (s : ℂ) :=
  fun _ _ => ⟨id, Eventually.of_forall fun _ _ => ⟨MeromorphicAt.id _, rfl⟩⟩

/-- A germ that is a constant `c` near the real `s` forces `A = c` on a punctured neighbourhood. -/
theorem eq_const_of_mk {s : ℝ} {A : ℂ → ℂ} (h : MeromorphicAt A s) {c : ℂ}
    (e : algebraMap ℂ (M (s : ℂ)) c = mk (s : ℂ) A h) : ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = c := by
  have := (mk_eq_mk (s : ℂ) (MeromorphicAt.const c _) h).1 e
  filter_upwards [this] with w hw
  exact hw.symm

/-- The jump family: `0` at `s ≤ 0`, `1` at `s > 0`. -/
def jump (s : ℝ) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) (if s ≤ 0 then 0 else 1)

/-- **Negative control (D-C, A6-G's hypothesis).** The jump family is **not** coherent on `ℝ`:
no single meromorphic function at `0` has its germs on both sides. (Each germ is a constant: a
family whose generator reads changed with `s` would fail the same way.) -/
theorem not_coh_jump : ¬ CohF Set.univ fun s _ => jump s := by
  intro h
  obtain ⟨A, eA⟩ := h 0 trivial
  obtain ⟨hA, -⟩ := eA.self_of_nhds trivial
  -- real points on each side where `A` is the constant
  have hside : ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = (if s ≤ 0 then 0 else 1) := by
    filter_upwards [eA] with s hs
    obtain ⟨hm, e⟩ := hs trivial
    exact eq_const_of_mk hm e
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · -- `A ≡ 0` near `0`; but `A = 1` near small `s > 0`
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 1) ∧
        ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0 := by
      have h0c : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z = 0 := by simpa only [Complex.ofReal_zero] using h0
      have h0' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z = 0 := eventually_nhdsWithin_iff.1 h0c
      have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h0'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hside, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with s hs1 hs2 hs3
      have hs3' : ¬ s ≤ 0 := not_le.2 hs3
      refine ⟨by simpa [hs3'] using hs1, ?_⟩
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs3)
      filter_upwards [nhdsWithin_le_nhds hs2,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with w hw hw'
      exact hw hw'
    obtain ⟨s, h1s, h0s⟩ := hpos.exists
    obtain ⟨w, hw1, hw0⟩ := (h1s.and h0s).exists
    rw [hw1] at hw0; exact one_ne_zero hw0
  · -- `A ≠ 0` near `0`; but `A = 0` near small `s < 0`
    have hneg : ∀ᶠ s : ℝ in 𝓝[<] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0) ∧
        ∀ᶠ w in 𝓝[≠] (s : ℂ), A w ≠ 0 := by
      have h1c : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z ≠ 0 := by simpa only [Complex.ofReal_zero] using h1
      have h1' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z ≠ 0 := eventually_nhdsWithin_iff.1 h1c
      have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h1'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hside, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with s hs1 hs2 hs3
      have hs3' : s ≤ 0 := le_of_lt hs3
      refine ⟨by simpa [hs3'] using hs1, ?_⟩
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt hs3)
      filter_upwards [nhdsWithin_le_nhds hs2,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with w hw hw'
      exact hw hw'
    obtain ⟨s, h0s, h1s⟩ := hneg.exists
    obtain ⟨w, hw0, hw1⟩ := (h0s.and h1s).exists
    exact hw1 hw0

/-! ## Review M-1: the germ at the point itself (the reviewer's counterexample and proof, a
permanent control) -/

/-- The isolated-point family: the germ `1` at `0`, the germ `0` elsewhere. -/
def iso (s : ℝ) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) (if s = 0 then 1 else 0)

/-- **The punctured form of D-C (v1's mutant C3) holds for `iso` at every point** (the punctured neighbourhood never sees the
isolated germ). -/
theorem iso_punct : ∀ r (_ : r ∈ (Set.univ : Set ℝ)), ∃ A : ℂ → ℂ,
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ _ : s ∈ (Set.univ : Set ℝ),
      ∃ h : MeromorphicAt A s, iso s = mk (s : ℂ) A h := by
  intro r _
  refine ⟨fun _ => 0, ?_⟩
  by_cases hr : r = 0
  · subst hr
    filter_upwards [self_mem_nhdsWithin] with s hs _
    refine ⟨MeromorphicAt.const 0 _, ?_⟩
    have hs' : ¬ s = 0 := hs
    unfold iso; simp only [hs', ite_false]; rfl
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hr)] with s hs _
    refine ⟨MeromorphicAt.const 0 _, ?_⟩
    have hs' : ¬ s = 0 := hs
    unfold iso; simp only [hs', ite_false]; rfl

/-- **Negative control (review M-1).** `iso` is **not** coherent: D-C constrains the germ at `r`
itself, which the punctured form does not, so v1's C3 is not equivalent on open `I` (here `ℝ`). -/
theorem not_coh_iso : ¬ CohF Set.univ fun s _ => iso s := by
  intro h
  obtain ⟨A, eA⟩ := h 0 trivial
  obtain ⟨hm0, e0⟩ := eA.self_of_nhds trivial
  have e0' : algebraMap ℂ (M ((0 : ℝ) : ℂ)) 1 = mk _ A hm0 := by
    rw [← e0]; show _ = iso 0; simp [iso]
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), A w = 1 := by
    simpa only [Complex.ofReal_zero] using eq_const_of_mk hm0 e0'
  have h1' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z = 1 := eventually_nhdsWithin_iff.1 h1
  have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h1'.eventually_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[≠] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0) ∧
      ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 1 := by
    filter_upwards [nhdsWithin_le_nhds eA, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with s hs1 hs2 hs3
    obtain ⟨hm, e⟩ := hs1 trivial
    have hs3' : ¬ s = 0 := hs3
    have e' : algebraMap ℂ (M (s : ℂ)) 0 = mk _ A hm := by
      rw [← e]; show _ = iso s; simp [iso, hs3']
    refine ⟨eq_const_of_mk hm e', ?_⟩
    have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs3'
    filter_upwards [nhdsWithin_le_nhds hs2, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)]
      with w hw hw'
    exact hw hw'
  obtain ⟨s, h0s, h1s⟩ := hs.exists
  obtain ⟨w, hw0, hw1⟩ := (h0s.and h1s).exists
  rw [hw0] at hw1; exact zero_ne_one hw1

/-! ## The run on `1/x` (as ADR 0042's tests) -/

/-- `X` has no local logarithm at `0` (ADR 0042's control). -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

/-- The run's certificate on `1/x` has the single log term `1·log x` and no root sum. -/
def isLog1 (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) => decide (c.logs = [((1 : ℚ), Lvl.x o.n)]) && c.roots.isEmpty
  | _ => false

theorem inv_x_log1 : isLog1 (.inv .x) = true := by decide +kernel

theorem inv_x_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
      c.logs = [((1 : ℚ), Lvl.x o.n)] ∧ c.roots = [] := by
  have := inv_x_log1
  unfold isLog1 at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    exact ⟨rc, o, h, c, hc, heq, this.1, this.2⟩
  · simp at this

theorem inv_x_cond {s : ℝ} (hs : 0 < s) : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, ne_of_gt hs]

/-- **The path test (checklist item 5).** `integrateExpr (1/x)` answers `integral` (the conclusion
names the run's answer). On `I = (0, ∞)`, with **any** family of the run's maps:
- (A6-Z) the points with a branch of the log argument `x` form a set in `codiscreteWithin I`;
- and in fact every point of `I` has one (the honest side of `excluded_meets_I`);
- (A6-NV) near `r = 1`, every hypothesis and the whole conclusion of A5a-R hold, the
  real-integrand clause included (v2, L-5). -/
theorem path_inv_x_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    (∀ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),
        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      {s : ℝ | ∀ hs : s ∈ Set.Ioi (0 : ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈
          codiscreteWithin (Set.Ioi (0 : ℝ)) ∧
      ∀ s (hs : s ∈ Set.Ioi (0 : ℝ)), ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)) ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 1, ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
        ∃ hF : AnalyticAt ℂ (cval (toK (.inv .x))) s,
          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK (.inv .x))) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 s, cval (toK (.inv .x)) t = ((realValAt t (.inv .x) : ℝ) : ℂ) := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, -⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun φ hφ => ⟨?_, fun s hs => ?_⟩, ?_⟩
  · have := (run_branches_codiscrete _ rc o h c hc _ isOpen_Ioi
      (fun s hs => inv_x_cond hs) φ hφ).1 (1, Lvl.x o.n) (by rw [hlogs]; exact List.mem_singleton_self _)
    exact this
  · -- `φ s x = X`, analytic and nonzero at `s > 0`
    rw [(hφ s hs).2.1]
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Set.mem_Ioi.1 hs)
    exact (branch_exists_iff _ _).2 ⟨id, analyticAt_id, hs0, rfl⟩
  · filter_upwards [integral_germ_real_nonvacuous _ rc o h c hc hr (r := 1)
      (inv_x_cond one_pos)] with s ⟨_, φ, hφ, _, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩
    exact ⟨φ, hφ, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

/-! ## Negative control: a checked certificate whose excluded set meets `I` -/

/-- On `e = x`, the run's certificate with a cancelling pair `1·log x − 1·log x` added is still
checked (S14′ admits vacuous terms). -/
def ctlPair : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      checkTowerIntegral o.T o.top
        ⟨c.v, ((1 : ℚ), Lvl.x o.n) :: ((-1 : ℚ), Lvl.x o.n) :: c.logs, c.roots⟩
  | _ => false

theorem ctlPair_ok : ctlPair = true := by decide +kernel

/-- **Negative control (A6-Z is not "no exclusions").** On `I = ℝ`, where `x`'s conditions (none)
hold everywhere, a checked certificate for the run's tower on `x` has an excluded point inside
`I`: at `0`, for every map of the run, its log argument `x` has no local logarithm. Yet A6-Z's
codiscreteness holds for it. (Non-vacuous, item 12: the certificate passes `checkTowerIntegral`,
and the point is a genuine zero of the argument; the integrand `x` is analytic there.) -/
theorem excluded_meets_I : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    ((1 : ℚ), Lvl.x o.n) ∈ c.logs ∧
    ∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      (0 : ℝ) ∉ {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∧
      {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈
          codiscreteWithin (Set.univ : Set ℝ) := by
  have := ctlPair_ok
  unfold ctlPair at this
  split at this
  · rename_i rc o h c0 _ _
    refine ⟨rc, o, h, _, this, List.mem_cons_self, fun φ hφ => ⟨fun h0 => ?_, ?_⟩⟩
    · obtain ⟨b, hb, e⟩ := h0 trivial
      rw [(hφ 0 trivial).2.1] at e
      exact no_log_X_at_zero ⟨b, by simpa using hb, by simpa using e⟩
    · exact (run_branches_codiscrete _ rc o h _ this Set.univ isOpen_univ
        (fun s _ cd hcd => by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd)
        φ hφ).1 _ List.mem_cons_self
  · simp at this

/-! ## A6-B: a period is reached, and the periods are not everything -/

/-- **Honest control (A6-B).** For `∫ 1/x` at `1`, the principal branch and the branch `+ 2πi`
give antiderivative germs differing by the nonzero period `2πi`. -/
theorem branch_change_nonzero : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ)) (ℓ ℓ' : Lvl o.n → M ((1 : ℝ) : ℂ)),
      LogBranches _ φ c ℓ ∧ LogBranches _ φ c ℓ' ∧
      antiGerm _ φ c ℓ (fun _ _ => 0) - antiGerm _ φ c ℓ' (fun _ _ => 0) =
        algebraMap ℂ _ (2 * Real.pi * Complex.I) ∧
      (2 * Real.pi * Complex.I : ℂ) ∈ periods c := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  obtain ⟨-, ⟨φ, hφ, -⟩, -⟩ := integral_germ_real _ rc o h c hc hr 1 (inv_x_cond one_pos)
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) := analyticAt_clog (by simp)
  have hlog' : AnalyticAt ℂ (fun z => Complex.log z + 2 * Real.pi * Complex.I) ((1 : ℝ) : ℂ) :=
    hlog.add analyticAt_const
  let ℓ : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ _ hlog'.meromorphicAt
  let ℓ' : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ _ hlog.meromorphicAt
  have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simp)
  have hb : ∀ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g ((1 : ℝ) : ℂ)),
      (∀ z, z ≠ 0 → Complex.exp (g z) = z) → LogBranches _ φ c (fun _ => mk _ g hg.meromorphicAt) := by
    intro g hg hexp cu hcu
    rw [hlogs, List.mem_singleton] at hcu
    subst hcu
    refine ⟨⟨_, hg, rfl⟩, ?_⟩
    rw [hφ.2.1, expAn_mk hg, X, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    exact hexp z hz
  refine ⟨rc, o, h, c, hc, hr, φ, ℓ, ℓ', hb _ hlog' fun z hz => ?_, hb _ hlog fun z hz => ?_, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_two_pi_mul_I, mul_one]
  · exact Complex.exp_log hz
  · simp only [antiGerm, hlogs, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Rat.cast_one, one_mul, ℓ, ℓ']
    rw [sub_eq_iff_eq_add,
      show algebraMap ℂ (M ((1 : ℝ) : ℂ)) (2 * Real.pi * Complex.I) =
        mk _ (fun _ => 2 * Real.pi * Complex.I) (MeromorphicAt.const _ _) from rfl,
      add_left_comm, add_right_inj, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring
  · have hm : ((1 : ℚ), Lvl.x o.n) ∈ c.logs := by rw [hlogs]; exact List.mem_singleton_self _
    exact AddSubgroup.subset_closure (.inl ⟨(1, Lvl.x o.n), hm, by simp⟩)

/-- **Negative control (A6-B).** The periods of `∫ 1/x`'s certificate are `2πiℤ`: `1` is not one
of them, so A6-B's conclusion is not "any constant". -/
theorem one_not_mem_periods : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧ (1 : ℂ) ∉ periods c := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun h1 => ?_⟩
  have hset : ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪
      {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α} : Set ℂ) =
      {2 * Real.pi * Complex.I} := by
    ext p; simp [hlogs, hroots]
  unfold periods at h1
  rw [hset, AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  have := congrArg Complex.re hk
  simp at this

/-! ## A6-C: beyond the certified interval, and a control where the condition fails -/

/-- Whether a run answers `integral`. -/
def isInt {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → Bool
  | .integral .. => true
  | .refused _ => false

set_option maxRecDepth 100000 in
theorem nv3_log : isInt (integrateC (.inv .x) (.log .x) 2) = true := by decide +kernel

/-- **Path test (A6-C).** `integrateC (1/x) (log x) 2` answers `integral`, certified on an interval
of radius at most `1` around `2`; A6-C gives `(log x)′ = 1/x` at `r = 100`, outside it. -/
theorem path_integrateC_far :
    HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 100 (.inv .x)) 100 := by
  have h := nv3_log
  revert h
  cases hr : integrateC (.inv .x) (.log .x) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    refine integrateC_hasDerivAt_all _ _ _ hr 100 fun cd hcd => ?_
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    rcases hcd with rfl | rfl <;> norm_num [Expr.Cond.RealHoldsAt, realValAt]
  | refused w => simp [isInt]

/-- **Negative control (A6-C at a point where the conditions fail).** At `r = 0` the integrand's own
condition (`1/x`: `x ≠ 0`) fails, and so does the conclusion: the real reading of `log x`
(`Real.log`, i.e. `log |x|`) is not differentiable at `0`. (This does not separate `G`'s conditions
from `e`'s; `k1_false` does, review L-2.) -/
theorem integrateC_zero_fails :
    ¬ (∀ cd ∈ (Expr.inv .x).conditions ++ (Expr.log .x).conditions, cd.RealHoldsAt 0) ∧
    ¬ HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 0 (.inv .x)) 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (.nonzero .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
    simp [Expr.Cond.RealHoldsAt, realValAt] at this
  · have hc : ContinuousAt Real.log 0 := by simpa [realValAt] using h.continuousAt
    exact (Real.continuousAt_log_iff.1 hc) rfl

/-! ## Review L-2: `G`'s conditions are needed (the reviewer's counterexample and proof, a
permanent control) -/

set_option maxRecDepth 100000 in
theorem k1_run : isInt (integrateC (.rat 1) (.exp (.log .x)) 2) = true := by decide +kernel

/-- **Negative control (review L-2).** At `−1` the integrand `1` has no conditions, `G = exp (log x)` reads as `|t|`, and
`(|t|)′ = −1 ≠ 1`. -/
theorem k1_false : (∀ cd ∈ (Expr.rat 1).conditions, cd.RealHoldsAt (-1)) ∧
    ¬ HasDerivAt (fun t => realValAt t (.exp (.log .x))) (realValAt (-1) (.rat 1)) (-1) := by
  refine ⟨by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins], fun h => ?_⟩
  have hf : (fun t : ℝ => -t) =ᶠ[𝓝 (-1)] fun t => realValAt t (Expr.exp (.log .x)) := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    simp only [realValAt]
    rw [Real.exp_log_of_neg ht]
  have h2 := (h.congr_of_eventuallyEq hf).unique ((hasDerivAt_id (-1 : ℝ)).neg)
  norm_num [realValAt] at h2

/-- **v1's mutant K1 (A6-C without `G`'s conditions) is false**: it would give `HasDerivAt` at `−1` for this run. -/
theorem k1_mutant_false
    (H : ∀ (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ} {hsample},
      integrateC e G x₀ = .integral c s hw hid hfam p hsample → ∀ r : ℝ,
      (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r) : False := by
  have h := k1_run
  revert h
  cases hr : integrateC (.rat 1) (.exp (.log .x)) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    exact k1_false.2 (H _ _ _ hr (-1) k1_false.1)
  | refused w => simp [isInt]

end Risch.Analytic.TestsA6a

#print axioms Risch.Analytic.A6.coherent_of_gens
#print axioms Risch.Analytic.A6.run_gens
#print axioms Risch.Analytic.A6.run_coherent
#print axioms Risch.Analytic.A6.branch_codiscrete
#print axioms Risch.Analytic.A6.run_branches_codiscrete
#print axioms Risch.Analytic.A6.run_branches_exist
#print axioms Risch.Analytic.A6.conditions_eventually
#print axioms Risch.Analytic.A6.integral_germ_real_nonvacuous
#print axioms Risch.Analytic.A6.antiGerm_sub_mem_periods
#print axioms Risch.Analytic.A6.sub_antiGerm_const
#print axioms Risch.Analytic.A6.integrateC_hasDerivAt_all
#print axioms Risch.Analytic.TestsA6a.not_coh_jump
#print axioms Risch.Analytic.TestsA6a.path_inv_x_a6
#print axioms Risch.Analytic.TestsA6a.excluded_meets_I
#print axioms Risch.Analytic.TestsA6a.branch_change_nonzero
#print axioms Risch.Analytic.TestsA6a.one_not_mem_periods
#print axioms Risch.Analytic.TestsA6a.path_integrateC_far
#print axioms Risch.Analytic.TestsA6a.integrateC_zero_fails
#print axioms Risch.Analytic.TestsA6a.not_coh_iso
#print axioms Risch.Analytic.TestsA6a.k1_mutant_false
