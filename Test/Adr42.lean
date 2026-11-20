import Risch.Analytic.Antideriv

/-! # ADR 0042 (stage A5a): tests and sanity checks

ADR 0042's tests (signed off as draft v2), ported unchanged: the embedding's sanity, the excluded
points' controls, degenerate certificates, the log-term path test `path_inv_x` through the run,
the run-level control `inv_x_silent_at_zero`, and the `log(−(x² + 1))` checks. The root-sum path
test is `Test/Kernel/Adr42Atan.lean`. Also the mutation spec's test body
(`notes/decisions/0042-mutants.json`). -/

noncomputable section

namespace Risch.Analytic.TestsA5a

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## D-E sanity: the embedding -/

example : toK (.rat 2) = .cst ((2 : ℚ) : QI) := rfl
example : toK (.log (.inv .x)) = .log (.inv .x) := rfl

/-- `toK` is injective on constants (it does not collapse `rat`). -/
theorem toK_rat_ne : toK (.rat 1) ≠ toK (.rat 2) := by
  simp only [toK, ne_eq, ExprK.cst.injEq]
  intro h
  have := Rat.cast_injective (α := QI) h
  norm_num at this

/-- `toK_eval` at a non-trivial structure: ADR 0041's `negDom` reads `1/x` as `1/X`. -/
example (r : ℝ) : (toK (.inv .x)).eval (σZ r) (negDom r).toExpLog (X (r : ℂ)) = (X (r : ℂ))⁻¹ :=
  toK_eval (σZ r) _ _ (.inv .x)

/-! ## `logDeriv_expAn`: sanity (`log' = 1/X` and the identity at `X`) -/

example (z₀ : ℂ) : Differential.logDeriv (expAn z₀ (X z₀)) = 1 := by
  rw [logDeriv_expAn z₀ (a := X z₀) ⟨id, analyticAt_id, rfl⟩, X_deriv]

/-! ## A5a-X: the excluded points, both sides -/

/-- **Negative control (a zero):** `X` has no local logarithm at `0`. -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

/-- **Negative control (a pole):** `X⁻¹` has no local logarithm at `0`. -/
theorem no_log_Xinv_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = (X 0)⁻¹ := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, -, hX⟩
  have hX0 : X (0 : ℂ) ≠ 0 := fun h => by
    have := X_deriv (0 : ℂ); rw [h, map_zero] at this; exact zero_ne_one this
  have h1 : X (0 : ℂ) * mk 0 g hg.meromorphicAt = 1 := by rw [← hX, mul_inv_cancel₀ hX0]
  rw [X, mk_mul, mk_one, mk_eq_mk] at h1
  have := eq_of_punctured 0 (continuousAt_id.mul hg.continuousAt) continuousAt_const h1
  simp at this

/-- **Honest control:** `X` has a local logarithm at `1` (`Complex.log`). -/
theorem log_X_at_one : ∃ a ∈ AnG 1, expAn 1 a = X 1 :=
  (branch_exists_iff 1 (X 1)).2 ⟨id, analyticAt_id, one_ne_zero, rfl⟩

/-! ## Degenerate certificates -/

/-- With no log terms and no root sums, the antiderivative is `φ v`, whatever the branches. -/
example {n : ℕ} {T : Tower n} {f : Lvl n} (z₀ : ℂ) (φ : Lvl n →+* M z₀) (v : Lvl n)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) :
    antiGerm z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ℓ ρ = φ v := by
  simp [antiGerm]

/-- Branch conditions are vacuous on an empty certificate part (any `ℓ`, `ρ`). -/
example {n : ℕ} {T : Tower n} {f : Lvl n} (z₀ : ℂ) (φ : Lvl n →+* M z₀) (v : Lvl n)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) :
    LogBranches z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ℓ ∧
      RootBranches z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ρ := by
  simp [LogBranches, RootBranches]

/-! ## The end-to-end path test (checklist item 5): `∫ 1/x` through the run, at `r = 1` -/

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

/-- **The path test.** `integrateExpr (1/x)` answers `integral` (the conclusion names the run's
answer, review L-1); at `r = 1`, with the run's map `φ` (which exists) and the branch
`ℓ x = log` (principal, analytic at `1`), the antiderivative germ `φ v + 1·log` has derivative the
germ of `F = z ↦ 1/z`, and `F` is the real integrand `t ↦ 1/t` on `ℝ` near `1`, read through
A5a-R's real-integrand clause (review L-2). Every stage is used: the run (`decide`), the embedding
and `kbridge` (A5a-R), `repOf_sound` (`rep_exists`), `checkTowerIntegral_sound_gen` and the branch
layer (`LogBranches`). -/
theorem path_inv_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ)) (ℓ : Lvl o.n → M ((1 : ℝ) : ℂ)),
    LogBranches ((1 : ℝ) : ℂ) φ c ℓ ∧
    (antiGerm ((1 : ℝ) : ℂ) φ c ℓ (fun _ _ => 0))′ =
      mk ((1 : ℝ) : ℂ) (fun z => z⁻¹) (analyticAt_id.inv (by norm_num)).meromorphicAt ∧
    ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ)⁻¹ = ((realValAt t (.inv .x) : ℝ) : ℂ) := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  have hcond : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt 1 := by
    intro cd hcd
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    subst hcd
    simp [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨-, ⟨φ, hφ, htop⟩, hall⟩ := integral_germ_real _ rc o h c hc hr 1 hcond
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) :=
    analyticAt_clog (by simp)
  let ℓ : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ Complex.log hlog.meromorphicAt
  have hℓ : LogBranches ((1 : ℝ) : ℂ) φ c ℓ := by
    intro cu hcu
    rw [hlogs, List.mem_singleton] at hcu
    subst hcu
    refine ⟨⟨_, hlog, rfl⟩, ?_⟩
    rw [hφ.2.1, expAn_mk hlog, X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 :=
      continuousAt_id.eventually_ne (by simp)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Complex.exp_log hz]
  have hρ : RootBranches ((1 : ℝ) : ℂ) φ c (fun _ _ => 0) := by
    intro rs hrs; rw [hroots] at hrs; simp at hrs
  obtain ⟨hF, hg, hreal⟩ := hall φ hφ htop ℓ _ hℓ hρ
  refine ⟨rc, o, h, c, hc, hr, φ, ℓ, hℓ, ?_, ?_⟩
  · rw [hg, mk_eq_mk]
    exact Eventually.of_forall fun z => rfl
  · -- the real-integrand clause: `cval (toK (1/x)) t = realValAt t (1/x)` near `1`
    filter_upwards [hreal] with t ht
    exact ht

/-! ## L-4: the run's own certificate is silent at its excluded point -/

/-- `X ≠ 0` in the germ field at `0` (`X′ = 1`). -/
theorem X_zero_ne : X (0 : ℂ) ≠ 0 := fun h => by
  have := X_deriv (0 : ℂ); rw [h, map_zero] at this; exact zero_ne_one this

/-- **The negative control on the run's certificate (review L-4).** `integrateExpr (1/x)` answers
`integral` with the log term `1·log x`. At `z₀ = 0`, in **every** exp/log structure `S`, the run's
map `φ` exists (`1/x` is defined: `X ≠ 0` as a germ), and for every such `φ` no branch choice
meets `LogBranches`: `φ x = X` has a zero at `0`. The honest side is `path_inv_x` at `1`. -/
theorem inv_x_silent_at_zero : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∀ S : ExpLog (M (0 : ℂ)),
      (∃ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ ∧
        φ o.top = (Expr.inv .x).eval S (X 0)) ∧
      ∀ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ →
        ¬ ∃ ℓ, LogBranches (0 : ℂ) φ c ℓ := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, -⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun S => ⟨rep_exists _ rc o h 0 S ⟨trivial, X_zero_ne⟩, ?_⟩⟩
  rintro φ hφ ⟨ℓ, hℓ⟩
  obtain ⟨hA, hE⟩ := hℓ (1, Lvl.x o.n) (by rw [hlogs]; exact List.mem_singleton_self _)
  exact no_log_X_at_zero ⟨_, hA, hE.trans hφ.2.1⟩

/-! ## M-1: the run answers `integral` on `log(−(x² + 1))` (no real point where ADR 0026's
conditions hold; the kernel run exceeds 12 GB, so it is pinned by `#guard`) -/

def isIntegral (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ _ _ (.integral _ _) => true
  | _ => false

#guard isIntegral (.log negq)

/-- ADR 0026's condition on `log(−(x² + 1))` holds at no real point. -/
example (r : ℝ) : ¬ ∀ cd ∈ (Expr.log negq).conditions, cd.RealHoldsAt r := by
  intro h
  have := h (.logArg negq) (by simp [negq, Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
  simp [Expr.Cond.RealHoldsAt, realValAt, negq] at this
  nlinarith [sq_nonneg r]

/-- The instance's domain is not the trivial one: its generator `log(−(z² + 1))` is a member. -/
example : mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt ∈ negqDom.A :=
  AddSubgroup.subset_closure rfl

end Risch.Analytic.TestsA5a

#print axioms Risch.Analytic.integral_germ_struct
#print axioms Risch.Analytic.integral_germ
#print axioms Risch.Analytic.integral_germ_real
#print axioms Risch.Analytic.branch_exists_iff
#print axioms Risch.Analytic.real_principal_hyps
#print axioms Risch.Analytic.TestsA5a.path_inv_x
#print axioms Risch.Analytic.TestsA5a.no_log_X_at_zero
#print axioms Risch.Analytic.TestsA5a.inv_x_silent_at_zero
#print axioms Risch.Analytic.negq_integral_nonvacuous
#print axioms Risch.Analytic.rep_exists_of_kbridge
#print axioms Risch.Analytic.rootArg_ne_zero
