import Risch.Analytic.Cross

/-! # ADR 0066 (stage A6c): the nondegenerate root-slot crossing (review G-4; kernel run)

The certificate
`Σ_{α² + 1 = 0} α·log(x² + α·x)` (`S_α = x(x + α)`) for `2/(x² + 1)`: every `S_α` has a real zero at
`0`, where the integrand is analytic, and each root slot contributes a nonzero analytic part. The run
on `2/(x² + 1)` costs about 10 GB under `import Risch` (sequential phase at the build). -/

noncomputable section

namespace Risch.Analytic.KernelA6c

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Build
open Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Helpers (copies from `Test/Adr66.lean`; test files are not modules) -/

/-- A family of the run's maps on any `J` where ADR 0026's conditions hold (A5a-R). -/
theorem run_family (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (J : Set ℝ)
    (hJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) := by
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hJ s hs)).2.1
  exact ⟨φ, fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2⟩

theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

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

theorem I_ne_negI : Complex.I ≠ -Complex.I := by
  intro h; have := congrArg Complex.im h; simp at this; norm_num at this

theorem singleton_discrete : ∀ x ∈ (Set.univ : Set ℝ), ∀ᶠ t in 𝓝[≠] x, t ∉ ({0} : Set ℝ) := by
  intro y _
  by_cases hy : y = 0
  · subst hy
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht
  · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hy)] with t ht
    exact ht

def PQ (l : List ℚ) : Poly ℚ := CompPoly.CPolynomial.ofArray l.toArray

def PL {n : ℕ} (l : List (Lvl n)) : Poly (Lvl n) := CompPoly.CPolynomial.ofArray l.toArray

def e2x : Expr := .mul (.rat 2) (.inv (.add (.mul .x .x) (.rat 1)))

/-- `R = z² + 1`, `S = x² + x·z`; `S·(x − z) − (x³ + x) = R·(−x)`;
`z·(dz S)·(x − z) = (x + (2x² + 1)z) + R·(−x − z)`: contributes `2x/(x³ + x) = 2/(x² + 1)`. -/
def rsQ (n : ℕ) : RootSumX n :=
  let x := Lvl.x n
  ⟨PQ [1, 0, 1], PL [x * x, x], PQ [1], PQ [0, -1/2], PL [x, -1], x * x * x + x, PL [-x], 1,
    PL [x, 2 * x * x + 1], PL [-x, -1]⟩

/-- The certificate `0 + Σ α·log S_α` on `2/(x² + 1)`'s run, checked, and the facts the test reads. -/
def ctlQX : Bool :=
  match integrateExpr e2x with
  | .ran _ o _ (.integral _ _) =>
      checkTowerIntegral o.T o.top ⟨0, [], [rsQ o.n]⟩ &&
      decide ((rsQ o.n).R.natDegree = 2) && decide ((rsQ o.n).R.coeff 0 = 1) &&
      decide ((rsQ o.n).R.coeff 1 = 0) && decide ((rsQ o.n).R.coeff 2 = 1) &&
      decide ((rsQ o.n).S.natDegree = 1) && decide ((rsQ o.n).S.coeff 0 = Lvl.x o.n * Lvl.x o.n) &&
      decide ((rsQ o.n).S.coeff 1 = Lvl.x o.n)
  | _ => false

theorem ctlQX_ok : ctlQX = true := by decide +kernel

theorem e2x_val (t : ℝ) : realValAt t e2x = 2 * (t * t + 1)⁻¹ := by
  simp only [e2x, realValAt]; push_cast; ring

theorem e2x_cond (s : ℝ) : ∀ cd ∈ e2x.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e2x, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  push_cast
  nlinarith [sq_nonneg s]

/-- `rootArg` of an `S` linear in `z`. -/
theorem rootArg_lin1 {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 1) {z₀ : ℂ}
    (φ : Lvl n →+* M z₀) (α : ℂ) :
    rootArg z₀ φ rs α = φ (rs.S.coeff 0) + φ (rs.S.coeff 1) * algebraMap ℂ (M z₀) α := by
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, toPoly_eval rs.S φ, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The continuous arguments: `arg(t + α)`, plus `π` on the left (where the factor `t` is negative). -/
def θQ (α : ℂ) (s : ℝ) : ℝ := Complex.arg ((s : ℂ) + α) + if s < 0 then Real.pi else 0

theorem add_mem_slit (t : ℝ) {α : ℂ} (hα : α = Complex.I ∨ α = -Complex.I) :
    (t : ℂ) + α ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rcases hα with rfl | rfl <;> simp

theorem contArg_θQ {α : ℂ} (hα : α = Complex.I ∨ α = -Complex.I) :
    ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ) * s + α * s) (θQ α) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hs0 : s ≠ 0 := hs.2
    have ha : ContinuousAt (fun s : ℝ => Complex.arg ((s : ℂ) + α)) s :=
      ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + α)
        (Complex.continuousAt_arg (add_mem_slit s hα))
        (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hi : ContinuousAt (fun s : ℝ => if s < 0 then Real.pi else 0) s := by
      rcases lt_or_gt_of_ne hs0 with h | h
      · refine ((continuousAt_const (y := Real.pi)).congr ?_)
        filter_upwards [Iio_mem_nhds h] with y hy
        simp [show y < 0 from hy]
      · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_)
        filter_upwards [Ioi_mem_nhds h] with y hy
        simp [not_lt.2 (le_of_lt (show 0 < y from hy))]
    exact (ha.add hi).continuousWithinAt
  · have hs0 : s ≠ 0 := hs.2
    have hfac : (s : ℂ) * s + α * s = (s : ℂ) * ((s : ℂ) + α) := by ring
    have hpol : (s : ℂ) + α = (‖(s : ℂ) + α‖ : ℂ) * Complex.exp (Complex.arg ((s : ℂ) + α) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    show (s : ℂ) * s + α * s = (‖(s : ℂ) * s + α * s‖ : ℂ) * Complex.exp ((θQ α s : ℂ) * Complex.I)
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hs0 with h | h
    · simp only [θQ, h, ↓reduceIte]
      rw [abs_of_neg h]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      conv_lhs => rw [hpol]
      ring
    · simp only [θQ, not_lt.2 h.le, ↓reduceIte]
      rw [abs_of_pos h]
      push_cast
      rw [add_zero]
      conv_lhs => rw [hpol]
      ring

theorem mem_pmI {α : ℂ} (hα : α ∈ ({Complex.I, -Complex.I} : Finset ℂ)) :
    α = Complex.I ∨ α = -Complex.I := by
  simpa using hα

/-- The data: the run on `2/(x² + 1)`, the checked certificate, a family of maps, and the
representatives `t² + αt` of the root-sum terms. -/
theorem quad_data : ∃ (rc : RepCert) (o : RepOut) (_ : repOf e2x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),
    (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      IsRep e2x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
    (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
    c.v = 0 ∧ c.logs = [] ∧ c.roots = [rsQ o.n] ∧ rootsC (rsQ o.n) = {Complex.I, -Complex.I} ∧
    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (Set.univ \ {0})
      (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (fun s => (s : ℂ) * s + α * s)) := by
  have hok := ctlQX_ok
  unfold ctlQX at hok
  split at hok
  · rename_i rc o h c0 hc0 hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hc, hd⟩, h0⟩, h1⟩, h2⟩, hSd⟩, hS0⟩, hS1⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr Set.univ fun s _ => e2x_cond s
    have hroots := rootsC_quad (rsQ o.n) 1 hd h0 h1 h2 Complex.I (-Complex.I) I_ne_negI
      (by rw [Complex.I_sq]; push_cast; ring) (by rw [neg_sq, Complex.I_sq]; push_cast; ring)
    refine ⟨rc, o, h, _, hc, φ, hφ, htop, rfl, rfl, rfl, hroots, ?_⟩
    intro rs hrs α _ t ht
    simp only [List.mem_singleton] at hrs
    subst hrs
    have hA : AnalyticAt ℂ (fun z : ℂ => z * z + α * z) (t : ℂ) :=
      (analyticAt_id.mul analyticAt_id).add (analyticAt_const.mul analyticAt_id)
    refine ⟨_, hA, ?_, Eventually.of_forall fun _ => rfl⟩
    show rootArg (t : ℂ) (φ t ht.1) (rsQ o.n) α = _
    rw [rootArg_lin1 _ hSd, hS0, hS1, map_mul, (hφ t ht.1).2.1]
    show mk _ id _ * mk _ id _ + mk _ id _ * mk _ (fun _ => α) (MeromorphicAt.const α _) = _
    rw [mk_mul, mk_mul, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.mul_apply, id]; ring
  · simp at hok

/-- `arg (t + i) = π/2 − arctan t` (ADR 0050's `Test/Kernel/Adr50Roots.lean`). -/
theorem arg_add_I (t : ℝ) : Complex.arg ((t : ℂ) + Complex.I) = Real.pi / 2 - Real.arctan t := by
  have hn : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
    have := Complex.norm_add_mul_I t 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at this
    rw [this, add_comm]
  rw [Complex.arg_of_im_pos (by simp), Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin]
  simp [hn]

/-- `arg (t − i) = −arg (t + i)` (ADR 0050's `Test/Kernel/Adr50Roots.lean`). -/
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

/-- The real form with the arguments `θQ`: `2·arctan t − π` off `0` (the `π`s cancel between the
conjugate slots, `Re(±i) = 0`). -/
theorem quad_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hl : c.logs = []) (hr : c.roots = [rsQ n]) (hR : rootsC (rsQ n) = {Complex.I, -Complex.I})
    (t : ℝ) : realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)
      (fun _ α s => θQ α s) t = 2 * Real.arctan t - Real.pi := by
  simp only [realForm, hl, hr, hR, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    add_zero, Complex.zero_re, zero_add]
  rw [Finset.sum_pair I_ne_negI]
  simp only [θQ, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, zero_sub,
    neg_zero, one_mul, neg_one_mul]
  rw [show ((t : ℂ) + -Complex.I) = (t : ℂ) - Complex.I by ring, arg_sub_I, arg_add_I]
  split_ifs <;> ring

/-- Any antiderivative of `2/(t² + 1)` on `ℝ` changes by `π` between `−1` and `1`. -/
theorem antideriv_e2x {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (realValAt t e2x) t) :
    F 1 - F (-1) = Real.pi := by
  have hG : ∀ t, HasDerivAt (fun s => F s - 2 * Real.arctan s) 0 t := fun t => by
    have h2 := (Real.hasDerivAt_arctan t).const_mul 2
    have := (hF t).sub h2
    convert this using 1
    rw [e2x_val]
    have : (1 + t ^ 2) = t * t + 1 := by ring
    rw [this]; ring
  have := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 (-1)
  simp only [Real.arctan_one, Real.arctan_neg] at this
  linarith

/-- **Path test (review G-4: a nondegenerate root-slot crossing).** On `2/(x² + 1)`'s run, the
checked certificate `Σ_{α² = −1} α·log(x² + αx)` has `Z = {0}` in `J = ℝ`; every hypothesis of
A6c-S∀/S∃ holds with the arguments `θQ`; the real form is `2·arctan t − π` off `0`; S∀'s `F` changes
by the same amount as `G_ℝ` between `−1` and `1` (no jump: both slots' `π`s cancel); and S∃ gives
continuous `θ'` with `F = G_ℝ(θ')` off `0`. -/
theorem path_cross_quad : ∃ (rc : RepCert) (o : RepOut) (_ : repOf e2x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    (∀ t ≠ 0, realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)
      (fun _ α s => θQ α s) t = 2 * Real.arctan t - Real.pi) ∧
    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t e2x) t) ∧
      (F 1 - realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)
          (fun _ α s => θQ α s) 1) -
        (F (-1) - realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)
          (fun _ α s => θQ α s) (-1)) = 0) ∧
    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ) * s + α * s) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t e2x) t) ∧
      ∀ t ≠ 0, F t = realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)
        θ' t) := by
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hv, hl, hr, hR, hS⟩ := quad_data
  have hV : RealRep (Set.univ \ {0}) (fun s hs => φ s hs.1 c.v) (fun _ => 0) := fun t ht =>
    ⟨fun _ => 0, analyticAt_const, by show φ t ht.1 c.v = _; rw [hv, map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  have hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ {0}) (fun s hs => φ s hs.1 cu.2)
      ((fun _ _ => 0 : Lvl o.n → ℝ → ℂ) cu.2) := by simp [hl]
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.univ \ {(0 : ℝ)},
      (s : ℂ) * s + α * s ≠ 0 := by
    intro rs hrs α hα s hs
    simp only [hr, List.mem_singleton] at hrs
    subst hrs
    rw [hR] at hα
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.2
    have hsa : (s : ℂ) + α ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rcases mem_pmI hα with rfl | rfl <;> simp at this
    rw [show (s : ℂ) * s + α * s = (s : ℂ) * ((s : ℂ) + α) by ring]
    exact mul_ne_zero hs0 hsa
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ) * s + α * s) (θQ α) := by
    intro rs hrs α hα _
    simp only [hr, List.mem_singleton] at hrs
    subst hrs
    rw [hR] at hα
    exact contArg_θQ (mem_pmI hα)
  refine ⟨rc, o, h, c, hc, fun t _ => quad_form c hl hr hR t, ?_, ?_⟩
  · obtain ⟨F, hF, -, -⟩ := realForm_cross_struct e2x rc o h c hc Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => e2x_cond s) φ hφ htop {0} singleton_discrete
      (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s) (fun _ α s => θQ α s)
      hV hU hS (by simp [hl]) hS0 hθ
    refine ⟨F, fun t => hF t trivial, ?_⟩
    rw [quad_form c hl hr hR, quad_form c hl hr hR, Real.arctan_one, Real.arctan_neg,
      Real.arctan_one]
    have := antideriv_e2x (fun t => hF t trivial)
    linarith
  · obtain ⟨θ', hθ', F, hF, hFR⟩ := realForm_cross_exists_struct e2x rc o h c hc Set.univ
      isOpen_univ isPreconnected_univ (fun s _ => e2x_cond s) φ hφ htop {0} singleton_discrete
      (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s) (fun _ α s => θQ α s)
      hV hU hS (by simp [hl]) hS0 hθ
    exact ⟨θ', hθ', F, fun t => hF t trivial, fun t ht => hFR t ⟨trivial, ht⟩⟩

end Risch.Analytic.KernelA6c

#print axioms Risch.Analytic.KernelA6c.ctlQX_ok
#print axioms Risch.Analytic.KernelA6c.path_cross_quad
