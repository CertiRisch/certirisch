import Risch.Analytic.RealForm

/-! # ADR 0050 review L-1: a non-real pair with `Re α ≠ 0` (kernel)

* `path_log_atan`: the run on `(x + 1)/(x² + 1)` (`v = 0`, no log term, one root sum
  `R = Z² − Z + 1/2`, `S = (x − 1) + 2Z`, roots `(1 ± i)/2`): on **all of `ℝ`**, with the
  representatives `t ± i` and the continuous arguments `arg(t ± i)`, the real form is
  `(1/2)·log(t² + 1) + arctan t − π/2`, with derivative `(t + 1)/(t² + 1)` (A6b-R). The `log` half
  is D-G's `Re α·log‖S_α‖` for non-real `α` (the term `path_atan` cannot see, `Re α = 0` there). -/

noncomputable section

namespace Risch.Analytic.KernelA6bL

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Helpers (copied from `Test/Kernel/Adr50Roots.lean`: test modules import only `Risch/`) -/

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

/-- `arg (t + i) = π/2 − arctan t`. -/
theorem arg_add_I (t : ℝ) : Complex.arg ((t : ℂ) + Complex.I) = Real.pi / 2 - Real.arctan t := by
  have hn : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
    have := Complex.norm_add_mul_I t 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at this
    rw [this, add_comm]
  rw [Complex.arg_of_im_pos (by simp), Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin]
  simp [hn]

/-- `arg (t − i) = −arg (t + i)`. -/
theorem arg_sub_I (t : ℝ) : Complex.arg ((t : ℂ) - Complex.I) = -Complex.arg ((t : ℂ) + Complex.I) := by
  have hc : (starRingEnd ℂ) ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
    simp [map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have hpi : Complex.arg ((t : ℂ) + Complex.I) ≠ Real.pi := by
    rw [arg_add_I]
    have := Real.arctan_lt_pi_div_two t
    have := Real.neg_pi_div_two_lt_arctan t
    intro h; linarith [Real.pi_pos]
  rw [← hc, Complex.arg_conj]
  simp only [hpi, ↓reduceIte]

/-- The roots of `R = Z² + c₁Z + c₀`, given two distinct ones. -/
theorem rootsC_quad2 {n : ℕ} (rs : RootSumX n) (c₀ c₁ : ℚ) (hd : rs.R.natDegree = 2)
    (h0 : rs.R.coeff 0 = c₀) (h1 : rs.R.coeff 1 = c₁) (h2 : rs.R.coeff 2 = 1) (a b : ℂ)
    (hab : a ≠ b) (ha : a ^ 2 + c₁ * a + c₀ = 0) (hb : b ^ 2 + c₁ * b + c₀ = 0) :
    rootsC rs = {a, b} := by
  classical
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : (CompPoly.CPolynomial.toPoly rs.R).natDegree = 2 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  have hne : P ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h => ?_
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hev : ∀ z : ℂ, P.eval z = z ^ 2 + c₁ * z + c₀ := fun z => by
    rw [hP, toPoly_eval rs.R (algebraMap ℚ ℂ), hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    rw [eq_ratCast (algebraMap ℚ ℂ) c₀, eq_ratCast (algebraMap ℚ ℂ) c₁]; push_cast; ring
  have hmem : ∀ z : ℂ, z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ) = 0 → z ∈ rootsC rs := fun z hz => by
    simp only [rootsC, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots' ).2 ⟨hne, by rw [Polynomial.IsRoot, hev, hz]⟩
  have hsub : ({a, b} : Finset ℂ) ⊆ rootsC rs := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hmem _ ha, hmem _ hb]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hab]
  calc (rootsC rs).card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ (CompPoly.CPolynomial.toPoly rs.R).natDegree := Polynomial.natDegree_map_le
    _ = 2 := hdeg

/-- `S = (x + μ) + κ·Z` read at `α` through a map reading `x` as `X`: the germ of
`z ↦ z + μ + κα`. -/
theorem rootArg_aff {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 1) {z₀ : ℂ}
    (φ : Lvl n →+* M z₀) (μ κ : ℂ)
    (h0 : φ (rs.S.coeff 0) = X z₀ + algebraMap ℂ (M z₀) μ)
    (hκ : φ (rs.S.coeff 1) = algebraMap ℂ (M z₀) κ) (α : ℂ) :
    ∃ hA : AnalyticAt ℂ (fun z => z + μ + κ * α) z₀,
      rootArg z₀ φ rs α = mk z₀ (fun z => z + μ + κ * α) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z => z + μ + κ * α) z₀ :=
    (analyticAt_id.add analyticAt_const).add analyticAt_const
  refine ⟨hA, ?_⟩
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, toPoly_eval rs.S φ, hdeg, Finset.sum_range_succ, Finset.sum_range_one, h0, hκ,
    pow_zero, mul_one, pow_one, ← map_mul]
  show mk z₀ id _ + mk z₀ (fun _ => μ) _ + mk z₀ (fun _ => κ * α) _ = _
  rw [mk_add, mk_add]; rfl

/-- `(x + 1)/(x² + 1)`. -/
def e4 : Expr := .mul (.add .x (.rat 1)) (.inv (.add (.mul .x .x) (.rat 1)))

/-- The run's certificate on `e4`: `v = 0`, no log term, one root sum `R = Z² − Z + 1/2`,
`S = (x − 1) + 2Z`. -/
def isLogAtan : Bool :=
  match integrateExpr e4 with
  | .ran _ o _ (.integral c _) =>
    decide (c.v = 0) && c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/2) &&
          decide (rs.R.coeff 1 = -1) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n - 1) && decide (rs.S.coeff 1 = 2)
      | _ => false
  | _ => false

theorem isLogAtan_ok : isLogAtan = true := by decide +kernel

theorem e4_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e4 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e4 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = 1/2 ∧ rs.R.coeff 1 = -1 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n - 1 ∧ rs.S.coeff 1 = 2 := by
  have := isLogAtan_ok
  unfold isLogAtan at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    obtain ⟨⟨hv, hl⟩, hr⟩ := this
    split at hr
    · rename_i rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
      exact ⟨rc, o, h, c, hc, rs, heq, hv, hl, hrs, h1, h2, h3, h4, h5, h6, h7⟩
    · simp at hr
  · simp at this

theorem e4_cond (s : ℝ) : ∀ cd ∈ e4.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e4, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have : (0 : ℝ) < s * s + 1 := by nlinarith
  exact ne_of_gt (by exact_mod_cast this)

/-- The roots `(1 ± i)/2`. -/
def αp : ℂ := (1 + Complex.I) / 2
def αm : ℂ := (1 - Complex.I) / 2

theorem αpm_ne : αp ≠ αm := by
  intro h
  have := congrArg Complex.im h
  simp [αp, αm] at this
  norm_num at this

theorem e4_roots {n : ℕ} (rs : RootSumX n) (hd : rs.R.natDegree = 2) (h0 : rs.R.coeff 0 = 1/2)
    (h1 : rs.R.coeff 1 = -1) (h2 : rs.R.coeff 2 = 1) : rootsC rs = {αp, αm} :=
  rootsC_quad2 rs (1/2) (-1) hd h0 h1 h2 _ _ αpm_ne
    (by simp only [αp]; push_cast; ring_nf; rw [Complex.I_sq]; ring)
    (by simp only [αm]; push_cast; ring_nf; rw [Complex.I_sq]; ring)

theorem mem_pm {α : ℂ} (hα : α ∈ ({αp, αm} : Finset ℂ)) : α = αp ∨ α = αm := by
  simp at hα; exact hα

/-- At the roots, `S(α) = t − 1 + 2α` is `t + i` or `t − i`. -/
theorem shift_p (t : ℝ) : (t : ℂ) - 1 + 2 * αp = (t : ℂ) + Complex.I := by simp only [αp]; ring
theorem shift_m (t : ℝ) : (t : ℂ) - 1 + 2 * αm = (t : ℂ) - Complex.I := by simp only [αm]; ring

theorem shift_mem' (t : ℝ) {α : ℂ} (hα : α = αp ∨ α = αm) :
    (t : ℂ) - 1 + 2 * α ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rcases hα with rfl | rfl
  · rw [shift_p]; simp
  · rw [shift_m]; simp

theorem contArg_shift' {α : ℂ} (hα : α = αp ∨ α = αm) :
    ContArg Set.univ (fun s : ℝ => (s : ℂ) - 1 + 2 * α)
      (fun s => Complex.arg ((s : ℂ) - 1 + 2 * α)) := by
  refine ⟨fun s _ => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Continuous (fun s : ℝ => (s : ℂ) - 1 + 2 * α) :=
    (Complex.continuous_ofReal.sub continuous_const).add continuous_const
  exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) - 1 + 2 * α)
    (Complex.continuousAt_arg (shift_mem' s hα)) hc.continuousAt).continuousWithinAt

/-- `log ‖t ± i‖ = (1/2)·log(t² + 1)`. -/
theorem log_norm_add_I (t : ℝ) : Real.log ‖(t : ℂ) + Complex.I‖ = Real.log (t ^ 2 + 1) / 2 := by
  have hn : ‖(t : ℂ) + Complex.I‖ = √(t ^ 2 + 1) := by
    have := Complex.norm_add_mul_I t 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at this
    rw [this]
  rw [hn, Real.log_sqrt (by positivity)]

theorem log_norm_sub_I (t : ℝ) : Real.log ‖(t : ℂ) - Complex.I‖ = Real.log (t ^ 2 + 1) / 2 := by
  have : (t : ℂ) - Complex.I = (starRingEnd ℂ) ((t : ℂ) + Complex.I) := by
    simp [map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [this, Complex.norm_conj, log_norm_add_I]

/-- The data of the run on `(x + 1)/(x² + 1)`: the certificate, the roots, a family of the run's
maps on `ℝ`, and the representatives `t − 1 + 2α` of the root-sum terms. -/
theorem logAtan_data : ∃ (rc : RepCert) (o : RepOut) (h : repOf e4 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e4 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
    rootsC rs = {αp, αm} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e4.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e4.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      ∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) - 1 + 2 * α) := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e4_run
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) =>
    (integral_germ_real e4 rc o h c hc hr s (e4_cond s)).2.1
  refine ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, e4_roots rs hRd hR0 hR1 hR2, φ,
    fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2, fun α _ t ht => ?_⟩
  obtain ⟨hA, e⟩ := rootArg_aff rs hSd (φ t ht) (-1) 2
    (by rw [hS0, map_sub, map_one, (hφ t ht).1.2.1, map_neg, map_one]; rfl)
    (by rw [hS1, map_ofNat, map_ofNat]) α
  refine ⟨_, hA, e, Eventually.of_forall fun s => ?_⟩
  show (s : ℂ) - 1 + 2 * α = (s : ℂ) + -1 + 2 * α
  ring

/-- **Path test (review L-1: a non-real pair with `Re α ≠ 0`, on all of `ℝ`).**
`integrateExpr ((x + 1)/(x² + 1))` answers `integral` with `v = 0` and one root sum over
`(1 ± i)/2`; with the representatives `t − 1 + 2α` (that is, `t ± i`) and the continuous arguments
`arg(t − 1 + 2α)`, every hypothesis of A6b-R holds on `ℝ`, the real form is
`(1/2)·log(t² + 1) + arctan t − π/2`, and it has derivative `(t + 1)/(t² + 1)` at every `t`. -/
theorem path_log_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e4 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e4 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧ rootsC rs = {αp, αm} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e4.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) - 1 + 2 * α)) ∧
      (∀ α ∈ rootsC rs, ContArg Set.univ (fun s : ℝ => (s : ℂ) - 1 + 2 * α)
        (fun s => Complex.arg ((s : ℂ) - 1 + 2 * α))) ∧
      ∀ t : ℝ,
        realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 1 + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) - 1 + 2 * α)) t =
            Real.log (t ^ 2 + 1) / 2 + Real.arctan t - Real.pi / 2 ∧
        HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 1 + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) - 1 + 2 * α))) ((t + 1) / (t ^ 2 + 1)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hR, φ, hφ, htop, hSrep⟩ := logAtan_data
  refine ⟨rc, o, h, c, hc, rs, hr, hroots, hR, φ, hφ, hSrep,
    fun α hα => contArg_shift' (mem_pm (hR ▸ hα)), fun t => ⟨?_, ?_⟩⟩
  · simp only [realForm, hl, hroots, hR, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      add_zero, Complex.zero_re, zero_add]
    rw [Finset.sum_pair αpm_ne, shift_p, shift_m, log_norm_add_I, log_norm_sub_I, arg_sub_I,
      arg_add_I]
    simp only [αp, αm]
    simp
    ring
  · have := realForm_hasDerivAt _ rc o h c hc hr Set.univ isOpen_univ (fun s _ => e4_cond s) φ hφ
      htop (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 1 + 2 * α)
      (fun _ α s => Complex.arg ((s : ℂ) - 1 + 2 * α))
      (by rw [hv]; intro t ht; exact ⟨fun _ => 0, analyticAt_const, by
        show φ t ht 0 = _; rw [map_zero]; rfl, Eventually.of_forall fun _ => rfl⟩)
      (by simp [hl])
      (fun rs' hrs' α hα => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα)
      (by simp [hl])
      (fun rs' hrs' α hα s _ => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
        exact Complex.slitPlane_ne_zero (shift_mem' s (mem_pm hα)))
      (fun rs' hrs' α hα _ => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
        exact contArg_shift' (mem_pm hα)) t trivial
    convert this using 1
    simp [realValAt, e4, sq, div_eq_mul_inv]

end Risch.Analytic.KernelA6bL
