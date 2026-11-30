import Risch.Analytic.RealForm

/-! # ADR 0050 (stage A6b): the root-sum path tests and the argument control (kernel)

* `path_atan`: the run on `1/(x² + 1)` (`v = 0`, one root sum `R = Z² + 1/4`, `S = x + 2Z`, roots
  `±i/2`, a non-real pair): on **all of `ℝ`**, with the continuous arguments `arg(t ± i)`, the real
  form is `arctan t − π/2`, with derivative `1/(t² + 1)` (A6b-R).
* `path_real_roots`: the run on `1/(x² − 2)` (`v = 0`, one root sum `R = Z² − 1/8`, `S = x − 4Z`,
  real roots `±√2/4`): on `(−√2, √2)`, where both `S(α)` have constant signs of opposite kinds, the
  real form is `(√2/4)·(log|t − √2| − log|t + √2|)`, with derivative `1/(t² − 2)`.
* `path_atan_nv`: A6b-NV on the same run at `0`, the continuous arguments constructed by A6b-E.
* `jump_arg_fails`, `structPointArg_false`: the same `1/(x² + 1)` data with an argument that is an
  argument at every point but jumps by `2π` at `0`: the real form is not differentiable at `0`, so
  A6b-S without the continuity of `θ` is false.
* `structNotOpen_false` (review L-2, the reviewer's proof): the same data on `J = (−∞, 0]`, where
  the jump lies outside `J`: A6b-S without `IsOpen J` is false. -/

noncomputable section

namespace Risch.Analytic.KernelA6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Root sums with a quadratic `R` and a linear `S` -/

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

/-- The roots of `R = Z² + c₀`, given two distinct ones. -/
theorem rootsC_quad {n : ℕ} (rs : RootSumX n) (c₀ : ℚ) (hd : rs.R.natDegree = 2)
    (h0 : rs.R.coeff 0 = c₀) (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) (a b : ℂ)
    (hab : a ≠ b) (ha : a ^ 2 + c₀ = 0) (hb : b ^ 2 + c₀ = 0) : rootsC rs = {a, b} := by
  classical
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : (CompPoly.CPolynomial.toPoly rs.R).natDegree = 2 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  have hne : P ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h => ?_
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hev : ∀ z : ℂ, P.eval z = z ^ 2 + c₀ := fun z => by
    rw [hP, toPoly_eval rs.R (algebraMap ℚ ℂ), hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    rw [eq_ratCast (algebraMap ℚ ℂ) c₀]; push_cast; ring
  have hmem : ∀ z : ℂ, z ^ 2 + (c₀ : ℂ) = 0 → z ∈ rootsC rs := fun z hz => by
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

/-- `S = x + κ·Z` read at `α` through a map reading `x` as `X`: the germ of `z ↦ z + κα`. -/
theorem rootArg_lin {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 1)
    (h0 : rs.S.coeff 0 = Lvl.x n) {z₀ : ℂ} (φ : Lvl n →+* M z₀) (hx : φ (Lvl.x n) = X z₀)
    (κ : ℂ) (hκ : φ (rs.S.coeff 1) = algebraMap ℂ (M z₀) κ) (α : ℂ) :
    ∃ hA : AnalyticAt ℂ (fun z => z + κ * α) z₀,
      rootArg z₀ φ rs α = mk z₀ (fun z => z + κ * α) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z => z + κ * α) z₀ := analyticAt_id.add analyticAt_const
  refine ⟨hA, ?_⟩
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, toPoly_eval rs.S φ, hdeg, Finset.sum_range_succ, Finset.sum_range_one, h0, hx, hκ,
    pow_zero, mul_one, pow_one, ← map_mul]
  show mk z₀ id _ + mk z₀ (fun _ => κ * α) _ = _
  rw [mk_add]; rfl

/-! ## `1/(x² + 1)`: a non-real pair -/

/-- `1/(x² + 1)`. -/
def e2 : Expr := .inv (.add (.mul .x .x) (.rat 1))

/-- The run's certificate on `e2`: `v = 0`, no log term, one root sum `R = Z² + 1/4`, `S = x + 2Z`. -/
def isAtanV : Bool :=
  match integrateExpr e2 with
  | .ran _ o _ (.integral c _) =>
    decide (c.v = 0) && c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/4) &&
          decide (rs.R.coeff 1 = 0) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = 2)
      | _ => false
  | _ => false

theorem isAtanV_ok : isAtanV = true := by decide +kernel

theorem e2_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = 1/4 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = 2 := by
  have := isAtanV_ok
  unfold isAtanV at this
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

theorem e2_cond (s : ℝ) : ∀ cd ∈ e2.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have : (0 : ℝ) < s * s + 1 := by nlinarith
  exact ne_of_gt (by exact_mod_cast this)

theorem I2_ne : Complex.I / 2 ≠ -(Complex.I / 2) := by
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

theorem e2_roots {n : ℕ} (rs : RootSumX n) (hd : rs.R.natDegree = 2) (h0 : rs.R.coeff 0 = 1/4)
    (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) :
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} :=
  rootsC_quad rs (1/4) hd h0 h1 h2 _ _ I2_ne
    (by ring_nf; rw [Complex.I_sq]; ring)
    (by ring_nf; rw [Complex.I_sq]; ring)

/-- `t + 2α` at the roots `±i/2` lies off the real axis. -/
theorem shift_mem (t : ℝ) {α : ℂ} (hα : α = Complex.I / 2 ∨ α = -(Complex.I / 2)) :
    (t : ℂ) + 2 * α ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rcases hα with rfl | rfl <;> simp

theorem contArg_shift {α : ℂ} (hα : α = Complex.I / 2 ∨ α = -(Complex.I / 2)) :
    ContArg Set.univ (fun s : ℝ => (s : ℂ) + 2 * α) (fun s => Complex.arg ((s : ℂ) + 2 * α)) := by
  refine ⟨fun s _ => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Continuous (fun s : ℝ => (s : ℂ) + 2 * α) :=
    Complex.continuous_ofReal.add continuous_const
  exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + 2 * α)
    (Complex.continuousAt_arg (shift_mem s hα)) hc.continuousAt).continuousWithinAt

/-- The real form of the atan data, for any arguments `θ`: `(θ(−i/2) − θ(i/2))/2`. -/
theorem atan_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (rs : RootSumX n)
    (hl : c.logs = []) (hr : c.roots = [rs])
    (hroots : rootsC rs = {Complex.I / 2, -(Complex.I / 2)}) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) :
    realForm c (fun _ => 0) (fun _ _ => 0) S θ t =
      (θ rs (-(Complex.I / 2)) t - θ rs (Complex.I / 2) t) / 2 := by
  simp only [realForm, hl, hr, hroots, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
    add_zero, Complex.zero_re, zero_add]
  rw [Finset.sum_pair I2_ne]
  simp
  ring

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

/-- The data of the run on `1/(x² + 1)`: the certificate, the roots, a family of the run's maps on
`ℝ`, and the representatives `t + 2α` of the root-sum terms. -/
theorem atan_data : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      ∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) + 2 * α) := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e2_run
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) =>
    (integral_germ_real e2 rc o h c hc hr s (e2_cond s)).2.1
  refine ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, e2_roots rs hRd hR0 hR1 hR2, φ,
    fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2, fun α _ t ht => ?_⟩
  obtain ⟨hA, e⟩ := rootArg_lin rs hSd hS0 (φ t ht) (hφ t ht).1.2.1 2
    (by rw [hS1, map_ofNat, map_ofNat]) α
  exact ⟨_, hA, e, Eventually.of_forall fun _ => rfl⟩

theorem mem_pair {α : ℂ} (hα : α ∈ ({Complex.I / 2, -(Complex.I / 2)} : Finset ℂ)) :
    α = Complex.I / 2 ∨ α = -(Complex.I / 2) := by simp at hα; exact hα

/-- A6b-R on the atan data with the honest arguments. -/
theorem atan_hasDerivAt {rc : RepCert} {o : RepOut} {h : repOf e2 rc = .ok o}
    {c : TowerIntegralCert o.T o.top} {hc : checkTowerIntegral o.T o.top c = true}
    {rs : RootSumX o.n} (hr : integrateExpr e2 = .ran rc o h (.integral c hc)) (hv : c.v = 0)
    (hl : c.logs = []) (hroots : c.roots = [rs])
    (hR : rootsC rs = {Complex.I / 2, -(Complex.I / 2)})
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ)))
    (hSrep : ∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
      (fun s => (s : ℂ) + 2 * α)) (t : ℝ) :
    HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
      (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))) (1 / (t ^ 2 + 1)) t := by
  have := realForm_hasDerivAt _ rc o h c hc hr Set.univ isOpen_univ (fun s _ => e2_cond s) φ hφ
    htop (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
    (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))
    (by rw [hv]; intro t ht; exact ⟨fun _ => 0, analyticAt_const, by
      show φ t ht 0 = _; rw [map_zero]; rfl, Eventually.of_forall fun _ => rfl⟩)
    (by simp [hl])
    (fun rs' hrs' α hα => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα)
    (by simp [hl])
    (fun rs' hrs' α hα s _ => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
      exact Complex.slitPlane_ne_zero (shift_mem s (mem_pair hα)))
    (fun rs' hrs' α hα _ => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
      exact contArg_shift (mem_pair hα)) t trivial
  convert this using 1
  simp [realValAt, e2, sq]

/-- **Path test (a non-real pair, on all of `ℝ`).** `integrateExpr (1/(x² + 1))` answers `integral`
with `v = 0` and one root sum over `±i/2`; with the representatives `t + 2α` and the continuous
arguments `arg(t + 2α)`, every hypothesis of A6b-R holds on `ℝ`, the real form is
`arctan t − π/2`, and it has derivative `1/(t² + 1)` at every `t` (A6b-R). -/
theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) + 2 * α)) ∧
      (∀ α ∈ rootsC rs, ContArg Set.univ (fun s : ℝ => (s : ℂ) + 2 * α)
        (fun s => Complex.arg ((s : ℂ) + 2 * α))) ∧
      ∀ t : ℝ,
        realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α)) t = Real.arctan t - Real.pi / 2 ∧
        HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))) (1 / (t ^ 2 + 1)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hR, φ, hφ, htop, hSrep⟩ := atan_data
  refine ⟨rc, o, h, c, hc, rs, hr, hroots, hR, φ, hφ, hSrep,
    fun α hα => contArg_shift (mem_pair (hR ▸ hα)), fun t => ⟨?_,
      atan_hasDerivAt hr hv hl hroots hR φ hφ htop hSrep t⟩⟩
  rw [atan_form c rs hl hroots hR]
  have e1 : (t : ℂ) + 2 * -(Complex.I / 2) = (t : ℂ) - Complex.I := by ring
  have e2' : (t : ℂ) + 2 * (Complex.I / 2) = (t : ℂ) + Complex.I := by ring
  simp only [e1, e2', arg_sub_I, arg_add_I]
  ring

/-! ## Negative control: an argument that jumps -/

/-- A jump at `0` is not continuous. -/
theorem step_not_continuousAt {c : ℝ} (hc : c ≠ 0) :
    ¬ ContinuousAt (fun s : ℝ => if 0 < s then c else 0) 0 := by
  intro h
  have h1 : Tendsto (fun s : ℝ => if 0 < s then c else 0) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => by
      simp only [show (0 : ℝ) < s from hs, ↓reduceIte])
  have h2 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [lt_self_iff_false, ↓reduceIte] at h2
  exact hc (tendsto_nhds_unique h1 h2)

/-- The honest arguments of `t + 2α`, with a `2π` jump at `0` at the root `i/2`. -/
def thetaJ (α : ℂ) (s : ℝ) : ℝ :=
  Complex.arg ((s : ℂ) + 2 * α) + if α = Complex.I / 2 ∧ 0 < s then 2 * Real.pi else 0

theorem thetaJ_pointwise (α : ℂ) (t : ℝ) :
    (t : ℂ) + 2 * α = (‖(t : ℂ) + 2 * α‖ : ℂ) * Complex.exp (thetaJ α t * Complex.I) := by
  unfold thetaJ
  split_ifs
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · simp only [add_zero]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- **Negative control (θ's continuity).** On the run for `1/(x² + 1)`, on `ℝ`, with a family of the
run's maps, the representatives `t + 2α`, and arguments `thetaJ` that are arguments at **every**
point but jump by `2π` at `0` (at `α = i/2`): every hypothesis of A6b-S holds except the continuity
in D-θ, and the real form is not differentiable at `0` (it jumps by `−π`). -/
theorem jump_arg_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun _ => 0) ∧ c.logs = [] ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep Set.univ
        (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (fun s => (s : ℂ) + 2 * α)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ (Set.univ : Set ℝ), (s : ℂ) + 2 * α ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ t ∈ (Set.univ : Set ℝ),
        (t : ℂ) + 2 * α = (‖(t : ℂ) + 2 * α‖ : ℂ) * Complex.exp (thetaJ α t * Complex.I)) ∧
      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
        (fun _ α s => thetaJ α s)) (realValAt 0 e2) 0 := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hR, φ, hφ, htop, hSrep⟩ := atan_data
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, htop, ?_, hl, fun rs' hrs' α hα => ?_,
    fun rs' hrs' α hα s _ => ?_, fun _ _ α _ t _ => thetaJ_pointwise α t, fun hd => ?_⟩
  · rw [hv]; intro t ht
    exact ⟨fun _ => 0, analyticAt_const, by show φ t ht 0 = _; rw [map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  · rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα
  · rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
    exact Complex.slitPlane_ne_zero (shift_mem s (mem_pair hα))
  · -- the honest real form is differentiable, so the jump would be continuous
    have hhon := (atan_hasDerivAt hr hv hl hroots hR φ hφ htop hSrep 0).continuousAt
    have hdiff := hhon.sub hd.continuousAt
    refine step_not_continuousAt (c := Real.pi) Real.pi_ne_zero (hdiff.congr ?_)
    refine Eventually.of_forall fun s => ?_
    show realForm _ _ _ _ _ s - realForm _ _ _ _ _ s = (if 0 < s then Real.pi else 0)
    rw [atan_form c rs hl hroots hR, atan_form c rs hl hroots hR]
    have hne : -(Complex.I / 2) ≠ Complex.I / 2 := I2_ne.symm
    simp only [thetaJ, hne, false_and, ↓reduceIte, true_and, add_zero]
    split_ifs <;> ring

/-- **Mutant S2, proved false.** A6b-S with the continuity of `θ` dropped (the representation
`S = ‖S‖·exp(iθ)` asked at every point of `J` only). -/
def StructPointArg : Prop :=
  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (_ : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (_ : RealRep J (fun s hs => φ s hs c.v) V)
    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ∀ t ∈ J, S rs α t = (‖S rs α t‖ : ℂ) * Complex.exp (θ rs α t * Complex.I)),
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t

theorem structPointArg_false : ¬ StructPointArg := by
  intro H
  obtain ⟨rc, o, h, c, hc, -, φ, hφ, htop, hV, hl, hS, hS0, hθ, hd⟩ := jump_arg_fails
  exact hd (H e2 o c hc Set.univ isOpen_univ (fun s _ => e2_cond s) φ hφ htop (fun _ => 0)
    (fun _ _ => 0) _ _ hV (by simp [hl]) hS (by simp [hl]) hS0
    (fun rs hrs α hα _ t ht => hθ rs hrs α hα t ht) 0 trivial)

/-! ## `1/(x² − 2)`: real roots -/

/-- `1/(x² − 2)`. -/
def e3 : Expr := .inv (.add (.mul .x .x) (.rat (-2)))

/-- The run's certificate on `e3`: `v = 0`, no log term, one root sum `R = Z² − 1/8`, `S = x − 4Z`. -/
def isRealRoots : Bool :=
  match integrateExpr e3 with
  | .ran _ o _ (.integral c _) =>
    decide (c.v = 0) && c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = -1/8) &&
          decide (rs.R.coeff 1 = 0) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = -4)
      | _ => false
  | _ => false

theorem isRealRoots_ok : isRealRoots = true := by decide +kernel

theorem e3_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e3 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e3 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = -1/8 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = -4 := by
  have := isRealRoots_ok
  unfold isRealRoots at this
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

/-- `√2/4`. -/
def a3 : ℝ := Real.sqrt 2 / 4

theorem a3_sq : (a3 : ℂ) ^ 2 + ((-1/8 : ℚ) : ℂ) = 0 := by
  have : (a3 : ℝ) ^ 2 = 1 / 8 := by
    simp only [a3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h' : ((a3 ^ 2 : ℝ) : ℂ) = 1 / 8 := by rw [this]; push_cast; ring
  push_cast at h' ⊢
  rw [h']; ring

theorem a3_pos : 0 < a3 := by unfold a3; positivity

theorem e3_cond {s : ℝ} (hs : s ∈ Set.Ioo (-Real.sqrt 2) (Real.sqrt 2)) :
    ∀ cd ∈ e3.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e3, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have h2 : s * s < 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [hs.1, hs.2, Real.sqrt_nonneg 2]
  push_cast
  intro h; linarith

/-- **Path test (real roots).** `integrateExpr (1/(x² − 2))` answers `integral` with one root sum
over the real roots `±√2/4`; on `(−√2, √2)`, with the representatives `t − 4α = t ∓ √2` (negative
and positive there), every hypothesis of A6b-R holds (no argument is needed: the roots are real),
the real form is `(√2/4)·(log|t − √2| − log|t + √2|)`, and it has derivative `1/(t² − 2)`. -/
theorem path_real_roots : ∃ (rc : RepCert) (o : RepOut) (h : repOf e3 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e3 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧
    rootsC rs = {(a3 : ℂ), -(a3 : ℂ)} ∧
    ∀ t ∈ Set.Ioo (-Real.sqrt 2) (Real.sqrt 2),
      realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)
          (fun _ _ _ => 0) t =
        a3 * (Real.log |t - Real.sqrt 2| - Real.log |t + Real.sqrt 2|) ∧
      HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)
        (fun _ _ _ => 0)) (1 / (t ^ 2 - 2)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e3_run
  have hab : (a3 : ℂ) ≠ -(a3 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [a3_pos]
  have hR : rootsC rs = {(a3 : ℂ), -(a3 : ℂ)} :=
    rootsC_quad rs (-1/8) hRd hR0 hR1 hR2 _ _ hab a3_sq (by rw [neg_sq]; exact a3_sq)
  have hmem : ∀ α ∈ rootsC rs, α = a3 ∨ α = -(a3 : ℂ) := fun α hα => by
    rw [hR] at hα; simpa using hα
  have h4a : 4 * a3 = Real.sqrt 2 := by unfold a3; ring
  let J := Set.Ioo (-Real.sqrt 2) (Real.sqrt 2)
  choose φ hφ using fun s (hs : s ∈ J) =>
    (integral_germ_real e3 rc o h c hc hr s (e3_cond hs)).2.1
  have hSrep : ∀ α ∈ rootsC rs, RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
      (fun s => (s : ℂ) - 4 * α) := fun α _ t ht => by
    obtain ⟨hA, e⟩ := rootArg_lin rs hSd hS0 (φ t ht) (hφ t ht).1.2.1 (-4)
      (by rw [hS1, map_neg, map_neg, map_ofNat, map_ofNat]) α
    refine ⟨_, hA, e, Eventually.of_forall fun _ => ?_⟩
    simp only; ring
  have hval : ∀ α ∈ rootsC rs, ∀ s : ℝ, ‖(s : ℂ) - 4 * α‖ =
      if α = a3 then |s - Real.sqrt 2| else |s + Real.sqrt 2| := fun α hα s => by
    rcases hmem α hα with rfl | rfl
    · simp only [↓reduceIte]
      rw [show (s : ℂ) - 4 * a3 = ((s - Real.sqrt 2 : ℝ) : ℂ) by push_cast; rw [← h4a]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    · simp only [hab.symm, ↓reduceIte]
      rw [show (s : ℂ) - 4 * -(a3 : ℂ) = ((s + Real.sqrt 2 : ℝ) : ℂ) by
        push_cast; rw [← h4a]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨rc, o, h, c, hc, rs, hr, hroots, hR, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [realForm, hl, hroots, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      add_zero, Complex.zero_re, zero_add]
    rw [hR, Finset.sum_pair hab]
    rw [hval _ (hR ▸ Finset.mem_insert_self _ _), hval _ (hR ▸ by simp)]
    simp [hab.symm]
    ring
  · have := realForm_hasDerivAt _ rc o h c hc hr J isOpen_Ioo (fun s hs => e3_cond hs) φ
      (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) (fun _ => 0) (fun _ _ => 0)
      (fun _ α s => (s : ℂ) - 4 * α) (fun _ _ _ => 0)
      (by rw [hv]; intro t ht; exact ⟨fun _ => 0, analyticAt_const, by
        show φ t ht 0 = _; rw [map_zero]; rfl, Eventually.of_forall fun _ => rfl⟩)
      (by simp [hl])
      (fun rs' hrs' α hα => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα)
      (by simp [hl])
      (fun rs' hrs' α hα s hs => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'
        rw [← norm_ne_zero_iff, hval α hα s]
        have h1 := hs.1; have h2 := hs.2
        split_ifs
        · exact abs_ne_zero.2 (by linarith)
        · exact abs_ne_zero.2 (by linarith))
      (fun rs' hrs' α hα him => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'
        exfalso; rcases hmem α hα with rfl | rfl <;> simp at him) t ht
    convert this using 1
    simp [realValAt, e3, sq]
    ring

/-- **Path test (A6b-NV on a root sum).** For `1/(x² + 1)` at `r = 0`: within `(0, 1)` there is an
interval on which every hypothesis of A6b-R holds, the continuous arguments of the non-real pair
constructed by A6b-E (`contArg_exists`), and the real form is an antiderivative of `1/(t² + 1)`. -/
theorem path_atan_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧
    ∃ (a b : ℝ) (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ), 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (1 / (t ^ 2 + 1)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, -, -, hroots, -⟩ := e2_run
  obtain ⟨a, b, h1, h2, h3, -, -, -, -, V, U, S, θ, -, -, -, -, -, hθ, hd⟩ :=
    realForm_nonvacuous _ rc o h c hc hr (r := 0) (e2_cond 0) one_pos
  refine ⟨rc, o, h, c, hc, hr, by simp [hroots], a, b, V, U, S, θ, h1, h2, by linarith, hθ,
    fun t ht => ?_⟩
  convert hd t ht using 1
  simp [realValAt, e2, sq]

/-! ## Negative control: `J` must be open (review L-2) -/

/-- **Mutant S4, proved false (review L-2).** A6b-S with `IsOpen J` dropped (everything else
verbatim). -/
def StructNotOpen : Prop :=
  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (_ : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (_ : RealRep J (fun s hs => φ s hs c.v) V)
    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t

/-- **Negative control (`J` not open; review L-2, the reviewer's proof).** On `J = (−∞, 0]`,
`jump_arg_fails`' arguments `thetaJ` (which jump just right of `0`, outside `J`) are continuous
arguments on `J`; every hypothesis of A6b-S but openness holds, and `G_ℝ` is not differentiable at
`0 ∈ J`. -/
theorem structNotOpen_false : ¬ StructNotOpen := by
  intro H
  obtain ⟨rc, o, h, c, hc, -, φ, hφ, htop, hV, hl, hS, hS0, hθ, hd⟩ := jump_arg_fails
  refine hd (H e2 o c hc (Set.Iic 0) (fun s _ => e2_cond s) (fun s _ => φ s trivial)
    (fun s _ => hφ s trivial) (fun s _ => htop s trivial) (fun _ => 0) (fun _ _ => 0) _ _
    (fun t _ => hV t trivial) (by simp [hl]) (fun rs hrs α hα t _ => hS rs hrs α hα t trivial)
    (by simp [hl]) (fun rs hrs α hα s _ => hS0 rs hrs α hα s trivial)
    (fun rs hrs α hα him => ⟨?_, fun t _ => hθ rs hrs α hα t trivial⟩) 0 (Set.mem_Iic.2 le_rfl))
  have hc : ContinuousOn (fun s : ℝ => Complex.arg ((s : ℂ) + 2 * α)) (Set.Iic 0) := fun s _ =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + 2 * α)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inr (by simp [him]))))
      (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  refine hc.congr fun s hs => ?_
  have : ¬ (0 : ℝ) < s := not_lt.2 hs
  simp [thetaJ, this]

end Risch.Analytic.KernelA6b
