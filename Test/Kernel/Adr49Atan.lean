import Risch.Analytic.Glue

/-! # ADR 0049 (stage A6a): the root-sum path test (kernel)

Ported from ADR 0049's draft (v2), with the root-sum A6-B test the lead asked for at the build
(`branch_change_atan`: the period `−π`). The run on `1/(x² + 1)` is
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


/-- `toPoly` of a polynomial evaluated through a ring hom is the sum of its first coefficients
(ADR 0042's `Adr42Atan` lemma). -/
theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

/-- **The root-sum A6-B test (the lead's brief, at the build).** On `∫ 1/(x² + 1)`'s run, at a real
point `s` near `0` where the run's map and branches exist (A6-NV), shifting the branch of
`log(x + 2α)` at the root `α = i/2` by `2πi` changes the antiderivative germ by
`(i/2)·2πi = −π`: a real period, the arctangent's jump, and an element of `periods c` (A6-B). -/
theorem branch_change_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ (φ : Lvl o.n →+* M (s : ℂ)) (ℓ : Lvl o.n → M (s : ℂ))
      (ρ ρ' : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧ RootBranches (s : ℂ) φ c ρ' ∧
      antiGerm (s : ℂ) φ c ℓ ρ' - antiGerm (s : ℂ) φ c ℓ ρ =
        algebraMap ℂ (M (s : ℂ)) (-Real.pi) ∧
      (-(Real.pi : ℂ)) ∈ periods c := by
  classical
  obtain ⟨rc, o, h, c, hc, rs, hr, -, hroots, hRd, hR0, hR1, hR2, -⟩ := e2_run
  -- `i/2` is a root of `R = Z² + 1/4`
  have hi2 : Complex.I / 2 ∈ rootsC rs := by
    simp only [rootsC, Multiset.mem_toFinset]
    have hne : (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) ≠ 0 := by
      refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h0 => ?_
      have := congrArg Polynomial.natDegree h0
      rw [← CompPoly.CPolynomial.natDegree_toPoly, hRd, Polynomial.natDegree_zero] at this
      exact absurd this (by norm_num)
    refine (Polynomial.mem_roots' ).2 ⟨hne, ?_⟩
    rw [Polynomial.IsRoot, toPoly_eval rs.R (algebraMap ℚ ℂ),
      ← CompPoly.CPolynomial.natDegree_toPoly, hRd]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1, hR2]
    push_cast
    ring_nf
    rw [Complex.I_sq]; norm_num
  have hper : (-(Real.pi : ℂ)) ∈ periods c := by
    have : (-(Real.pi : ℂ)) = 2 * Real.pi * Complex.I * (Complex.I / 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]
    exact AddSubgroup.subset_closure (.inr ⟨rs, by rw [hroots]; exact List.mem_singleton_self _,
      _, hi2, rfl⟩)
  refine ⟨rc, o, h, c, hc, hr, ?_⟩
  filter_upwards [integral_germ_real_nonvacuous _ rc o h c hc hr (r := 0) (e2_cond 0)]
    with s ⟨_, φ, _, _, ℓ, ρ, hℓ, hρ, _⟩
  let K : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) (2 * Real.pi * Complex.I)
  have hK : K ∈ AnG (s : ℂ) := ⟨_, analyticAt_const, rfl⟩
  have hK1 : expAn (s : ℂ) K = 1 :=
    (expAn_eq_one_iff (s : ℂ) hK).2 ⟨1, by simp [K]⟩
  let ρ' : RootSumX o.n → ℂ → M (s : ℂ) := fun rs' α =>
    if α = Complex.I / 2 then ρ rs' α + K else ρ rs' α
  have hρ' : RootBranches (s : ℂ) φ c ρ' := by
    intro rs' hrs' α hα
    obtain ⟨hA, hE⟩ := hρ rs' hrs' α hα
    by_cases hα2 : α = Complex.I / 2
    · subst hα2
      simp only [ρ', ↓reduceIte]
      exact ⟨(anSub (s : ℂ)).add_mem hA hK, by rw [expAn_add hA hK, hK1, mul_one, hE]⟩
    · simp only [ρ', hα2, ↓reduceIte]; exact ⟨hA, hE⟩
  refine ⟨φ, ℓ, ρ, ρ', hℓ, hρ, hρ', ?_, hper⟩
  simp only [antiGerm, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ rootsC rs, algebraMap ℂ (M (s : ℂ)) α * ρ' rs α -
      algebraMap ℂ (M (s : ℂ)) α * ρ rs α =
      if α = Complex.I / 2 then algebraMap ℂ (M (s : ℂ)) (-Real.pi) else 0 := by
    intro α _
    by_cases hα2 : α = Complex.I / 2
    · subst hα2
      simp only [ρ', ↓reduceIte]
      rw [mul_add, add_sub_cancel_left, ← map_mul]
      congr 1; ring_nf; rw [Complex.I_sq]; ring
    · simp only [ρ', hα2, ↓reduceIte, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (rootsC rs)]
  simp only [hi2, ↓reduceIte]

end Risch.Analytic.KernelA6a

#print axioms Risch.Analytic.KernelA6a.path_atan_a6
#print axioms Risch.Analytic.KernelA6a.branch_change_atan
