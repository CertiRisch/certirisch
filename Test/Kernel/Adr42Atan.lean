import Risch.Analytic.Antideriv

/-! # ADR 0042 (stage A5a): the root-sum path test (kernel)

ADR 0042's `path_atan` (signed off as draft v2, decision 4), ported unchanged: `integrateExpr
(1/(x² + 1))` by `decide +kernel` (22 s, 7.7 GB alone in the draft), so it runs in the sequential
phase (`scripts/run_tests.py`'s `TIMED` / `RSS_MB`). -/

noncomputable section

namespace Risch.Analytic.KernelA5a

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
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

/-- `toPoly` of a degree-`d` polynomial is the sum of its first coefficients. -/
theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

/-- **The root-sum path test.** `integrateExpr (1/(x² + 1))` answers `integral` with one root sum;
at `r = 0`, with the run's map `φ` and, for each root `α` (`α² = −1/4`, so `x + 2α ≠ 0` at `0`), a
local logarithm `ρ α` of `x + 2α` (`branch_exists_iff`), the antiderivative germ has derivative the
germ of `z ↦ 1/(z² + 1)`. The conclusion names the run's answer (review L-1). -/
theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((0 : ℝ) : ℂ)) (ρ : RootSumX o.n → ℂ → M ((0 : ℝ) : ℂ)),
    RootBranches ((0 : ℝ) : ℂ) φ c ρ ∧ ∃ hF : AnalyticAt ℂ (fun z => (z * z + 1)⁻¹) ((0 : ℝ) : ℂ),
    (antiGerm ((0 : ℝ) : ℂ) φ c (fun _ => 0) ρ)′ = mk ((0 : ℝ) : ℂ) _ hF.meromorphicAt := by
  classical
  obtain ⟨rc, o, h, c, hc, rs, hr, hlogs, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e2_run
  have hcond : ∀ cd ∈ e2.conditions, cd.RealHoldsAt 0 := by
    intro cd hcd
    simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    subst hcd
    simp [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨-, ⟨φ, hφ, htop⟩, hall⟩ := integral_germ_real e2 rc o h c hc hr 0 hcond
  -- every root α of R satisfies α² + 1/4 = 0, so α ≠ 0
  have hroot : ∀ α ∈ rootsC rs, α ≠ 0 := by
    intro α hα
    simp only [rootsC, Multiset.mem_toFinset] at hα
    have hev := (Polynomial.mem_roots'.1 hα).2
    rw [Polynomial.IsRoot, toPoly_eval rs.R (algebraMap ℚ ℂ) α,
      ← CompPoly.CPolynomial.natDegree_toPoly, hRd] at hev
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1, hR2] at hev
    rintro rfl
    norm_num at hev
  -- `S_rs(α)` read through `φ` is `X + 2α`
  have harg : ∀ α : ℂ, rootArg ((0 : ℝ) : ℂ) φ rs α =
      mk ((0 : ℝ) : ℂ) (fun z => z + 2 * α) (analyticAt_id.add analyticAt_const).meromorphicAt := by
    intro α
    rw [rootArg, toPoly_eval rs.S φ, ← CompPoly.CPolynomial.natDegree_toPoly, hSd,
      Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1, hφ.2.1, map_ofNat]
    simp only [pow_zero, mul_one, pow_one]
    rw [X, show (2 : M ((0 : ℝ) : ℂ)) = algebraMap ℂ _ 2 from (map_ofNat _ 2).symm]
    rfl
  have hex : ∀ α ∈ rootsC rs, ∃ a ∈ AnG ((0 : ℝ) : ℂ), expAn _ a = rootArg ((0 : ℝ) : ℂ) φ rs α :=
    fun α hα => (branch_exists_iff _ _).2 ⟨_, analyticAt_id.add analyticAt_const,
      by simpa using mul_ne_zero two_ne_zero (hroot α hα), harg α⟩
  let ρ : RootSumX o.n → ℂ → M ((0 : ℝ) : ℂ) := fun rs' α =>
    if hα : rs' = rs ∧ α ∈ rootsC rs then (hex α hα.2).choose else 0
  have hρ : RootBranches ((0 : ℝ) : ℂ) φ c ρ := by
    intro rs' hrs' α hα
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    simp only [ρ, dite_eq_left (And.intro rfl hα)]
    exact (hex α hα).choose_spec
  have hℓ : LogBranches ((0 : ℝ) : ℂ) φ c (fun _ => 0) := by
    intro cu hcu; rw [hlogs] at hcu; simp at hcu
  obtain ⟨hF, hg, -⟩ := hall φ hφ htop _ ρ hℓ hρ
  have hfun : cval (toK e2) = fun z => (z * z + 1)⁻¹ := by
    funext z; simp [e2, toK, cval]
  revert hF hg; rw [hfun]; intro hF hg
  exact ⟨rc, o, h, c, hc, hr, φ, ρ, hρ, hF, hg⟩

end Risch.Analytic.KernelA5a

#print axioms Risch.Analytic.KernelA5a.path_atan
