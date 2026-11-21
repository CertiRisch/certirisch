
/-! # ADR 0049 (stage A6a): the root-sum path test (kernel)

Appended after `DraftA6a.lean` and `TestsA6a.lean` (no `import` line). The run on `1/(x² + 1)` is
ADR 0042's `e2_atan` (`decide +kernel`, 22 s and 7.7 GB alone there), copied. On `I = ℝ`, where
`x² + 1 ≠ 0`, A6-Z holds for the root-sum terms `x + 2α` (`α² = −1/4`), and A6-NV gives the full
A5a-R meaning near `0`. -/

noncomputable section

namespace Risch.Analytic.KernelA6a

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-- `1/(x² + 1)`. -/
def e2 : Expr := .inv (.add (.mul .x .x) (.rat 1))

/-- The run's certificate on `e2`: no log term, one root sum with `R = Z² + 1/4`, `S = x + 2Z`
(`Σ_{α² = −1/4} α·log(x + 2α)`, the arctangent). -/
def isAtan (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/4) && decide (rs.R.coeff 1 = 0)
          && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1)
          && decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = 2)
      | _ => false
  | _ => false

theorem e2_atan : isAtan e2 = true := by decide +kernel

theorem e2_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = 1/4 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = 2 := by
  have := e2_atan
  unfold isAtan at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, List.isEmpty_iff] at this
    obtain ⟨hl, hr⟩ := this
    split at hr
    · rename_i rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
      exact ⟨rc, o, h, c, hc, rs, heq, hl, hrs, h1, h2, h3, h4, h5, h6, h7⟩
    · simp at hr
  · simp at this

theorem e2_cond (s : ℝ) : ∀ cd ∈ e2.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have : (0 : ℝ) < s * s + 1 := by nlinarith
  exact ne_of_gt (by exact_mod_cast this)

/-- **The root-sum path test.** `integrateExpr (1/(x² + 1))` answers `integral` with one root sum.
On `I = ℝ`, for **any** family of the run's maps, every root-sum term's branch points form a set
in `codiscreteWithin ℝ` (A6-Z, through `rootArg_coherent`); and near `0` every hypothesis and the
conclusion of A5a-R hold (A6-NV), root branches included. -/
theorem path_atan_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧
    (∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈
          codiscreteWithin (Set.univ : Set ℝ)) ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
        ∃ hF : AnalyticAt ℂ (cval (toK e2)) s,
          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e2)) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 s, cval (toK e2) t = (realValAt t e2 : ℂ) := by
  obtain ⟨rc, o, h, c, hc, rs, hr, -, hroots, -⟩ := e2_run
  refine ⟨rc, o, h, c, hc, hr, by simp [hroots], fun φ hφ => ?_, ?_⟩
  · exact (run_branches_codiscrete _ rc o h c hc Set.univ isOpen_univ
      (fun s _ => e2_cond s) φ hφ).2
  · filter_upwards [integral_germ_real_nonvacuous _ rc o h c hc hr (r := 0) (e2_cond 0)]
      with s ⟨_, φ, hφ, _, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩
    exact ⟨φ, hφ, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

end Risch.Analytic.KernelA6a

#print axioms Risch.Analytic.KernelA6a.path_atan_a6
