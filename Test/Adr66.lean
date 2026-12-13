import Risch.Analytic.Cross

/-! # ADR 0066 (stage A6c): tests

Signed off with the draft (v2, ADR 0066 §13; §14's additions): the negative controls (rule 9) on the
generic lemmas (`crossK_needs_analytic`, `forced_jump`, `noJump_false`, `globalNoCont_false`,
`globalNoLattice_false`, `no_antideriv_inv`), decision 5's controls (`cont_not_cond`,
`cont_not_cond_interval`, `removable_not_cont`), the mutated statement `crossRe_false`, the
lattice's multiplicity and exactness (`lattice_multiplicity`, `exact_removes_jump`), even-order zeros
(`even_order_no_jump`, `even_order_nonzero`), and the path tests through kernel-checked runs on `x`'s
tower (`path_cross_excl`, `path_cross_pair`, `path_cross_pair2`, `path_x_headline`). The
nondegenerate root-slot crossing on `2/(x² + 1)` is in `Test/Kernel/Adr66Quad.lean`. -/

noncomputable section

namespace Risch.Analytic.TestsA6c

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Build
open Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## A6c-K needs the integrand analytic -/

theorem ord_id_zero : meromorphicOrderAt (fun z : ℂ => z) 0 = 1 := by
  have := meromorphicOrderAt_id_sub_const (x := (0 : ℂ))
  simpa using this

theorem ordZ_id_zero : ordZ (fun z : ℂ => z) 0 = 1 := by
  simp [ordZ, ord_id_zero]

/-- **Control (A6c-K without `hf` is false).** `f = 1/z`, `V = 0`, `U = z`, `c = 1`: the identity
holds near `0` (punctured), every hypothesis but `f`'s analyticity holds, and `Σ cᵢ·ord Uᵢ = 1`. -/
theorem crossK_needs_analytic : ¬ ∀ (f V : ℂ → ℂ) (U : Fin 1 → ℂ → ℂ) (c : Fin 1 → ℂ),
    MeromorphicAt V 0 →
    (∀ i ∈ (Finset.univ : Finset (Fin 1)), MeromorphicAt (U i) 0 ∧ meromorphicOrderAt (U i) 0 ≠ ⊤) →
    (f =ᶠ[𝓝[≠] (0 : ℂ)] fun z => deriv V z + ∑ i, c i * logDeriv (U i) z) →
    ∑ i, c i * (ordZ (U i) 0 : ℂ) = 0 := by
  intro H
  have h := H (fun z => z⁻¹) (fun _ => 0) (fun _ z => z) (fun _ => 1) (MeromorphicAt.const 0 0)
    (fun _ _ => ⟨MeromorphicAt.id 0, by rw [ord_id_zero]; exact WithTop.coe_ne_top⟩)
    (Eventually.of_forall fun z => by simp [logDeriv_apply])
  simp [ordZ_id_zero] at h

/-! ## The forced θ-jump (A6c-K′'s integers can be nonzero) -/

/-- Arguments of `t` on each side, chosen so that the conjugate slots disagree on the left. -/
def thL (s : ℝ) : ℝ := if s < 0 then Real.pi else 0
def thR (s : ℝ) : ℝ := if s < 0 then -Real.pi else 0

theorem contArg_side (θ : ℝ → ℝ) (a : ℝ) (ha : Complex.exp (a * Complex.I) = -1)
    (hθl : ∀ s < 0, θ s = a) (hθr : ∀ s, 0 < s → θ s = 0) :
    ContArg (Set.Ioo (-1) 0) (fun s : ℝ => (s : ℂ)) θ ∧
      ContArg (Set.Ioo 0 1) (fun s : ℝ => (s : ℂ)) θ := by
  refine ⟨⟨?_, fun s hs => ?_⟩, ⟨?_, fun s hs => ?_⟩⟩
  · exact (continuousOn_const (c := a)).congr fun s hs => hθl s hs.2
  · rw [hθl s hs.2, ha, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hs.2]
    push_cast; ring
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun s hs => hθr s hs.1
  · rw [hθr s hs.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    simp

/-- **Control (the ∀ form's integers are not always zero).** The data `f = 0`, `V = 0`,
`U₁ = U₂ = z`, `c = (i, −i)` meet every hypothesis of A6c-K′ at `0` with the arguments `thL`,
`thR`; the real form `−θ₁ + θ₂` tends to `−2π` from the left and to `0` from the right. So a
statement claiming "no jump" for every choice of arguments (mutant X1) is false, and the ∃ form's
re-choice is needed. (The same certificate shape passes `checkTowerIntegral` on the run:
`S2Check.lean`'s `ctlConj_ok`, A6cd-S2.) -/
theorem forced_jump :
    let c : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let θ : Fin 2 → ℝ → ℝ := ![thL, thR]
    let R := fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
      ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)
    Tendsto R (𝓝[<] 0) (𝓝 (-(2 * Real.pi))) ∧ Tendsto R (𝓝[>] 0) (𝓝 0) := by
  intro c θ R
  have hl : ∀ t < (0 : ℝ), R t = -(2 * Real.pi) := fun t ht => by
    simp [R, c, θ, Fin.sum_univ_two, thL, thR, ht]; ring
  have hr : ∀ t, (0 : ℝ) < t → R t = 0 := fun t ht => by
    simp [R, c, θ, Fin.sum_univ_two, thL, thR, not_lt.2 ht.le]
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hl t ht).symm
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hr t ht).symm

theorem forced_jump_hyps :
    (∀ i ∈ (Finset.univ : Finset (Fin 2)),
      MeromorphicAt ((fun _ z => z : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ∧
        meromorphicOrderAt ((fun _ z => z : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ≠ ⊤) ∧
    ((fun _ => (0 : ℂ)) =ᶠ[𝓝[≠] ((0 : ℝ) : ℂ)] fun z => deriv (fun _ => (0 : ℂ)) z +
      ∑ i : Fin 2, (![Complex.I, -Complex.I] : Fin 2 → ℂ) i * logDeriv (fun z : ℂ => z) z) ∧
    (∀ i : Fin 2, ContArg (Set.Ioo (-1) 0) (fun s : ℝ => (s : ℂ)) ((![thL, thR] : Fin 2 → ℝ → ℝ) i)
      ∧ ContArg (Set.Ioo 0 1) (fun s : ℝ => (s : ℂ)) ((![thL, thR] : Fin 2 → ℝ → ℝ) i)) := by
  refine ⟨fun _ _ => ⟨MeromorphicAt.id _, by
    simp only [Complex.ofReal_zero]; rw [ord_id_zero]; exact WithTop.coe_ne_top⟩,
    Eventually.of_forall fun z => by simp [Fin.sum_univ_two], fun i => ?_⟩
  fin_cases i
  · exact contArg_side thL Real.pi (by rw [Complex.exp_pi_mul_I])
      (fun s hs => by simp [thL, hs]) (fun s hs => by simp [thL, not_lt.2 hs.le])
  · refine contArg_side thR (-Real.pi) ?_ (fun s hs => by simp [thR, hs])
      (fun s hs => by simp [thR, not_lt.2 hs.le])
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-! ## A condition failing inside `J`: no antiderivative -/

theorem invx_val (t : ℝ) : realValAt t (.inv .x) = t⁻¹ := rfl

/-- **Control (A6c-R needs the conditions on all of `J`).** On `(−1, 1)`, where `x ≠ 0` fails at
`0`, the real integrand `t ↦ t⁻¹` (Lean's `0⁻¹ = 0` at `0`) has no antiderivative. -/
theorem no_antideriv_inv : ¬ ∃ F : ℝ → ℝ,
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (realValAt t (.inv .x)) t := by
  rintro ⟨F, hF⟩
  -- on `(0, 1)`, `F − log` is constant
  have hconst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t - Real.log t = F (1 / 2) - Real.log (1 / 2) := by
    intro t ht
    have hd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => F s - Real.log s) 0 y := by
      intro y hy
      have h1 := hF y ⟨by linarith [hy.1], hy.2⟩
      have h2 := Real.hasDerivAt_log hy.1.ne'
      rw [invx_val] at h1
      have := h1.sub h2
      rwa [sub_self] at this
    exact const_Ioo hd ht ⟨by norm_num, by norm_num⟩
  -- `F` is continuous at `0`, but `log t → −∞`
  have hc : ContinuousAt F 0 := (hF 0 ⟨by norm_num, by norm_num⟩).continuousAt
  have hlog : Tendsto (fun t => F t - (F (1 / 2) - Real.log (1 / 2))) (𝓝[>] 0) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    linarith [hconst t ht]
  have hfin : Tendsto (fun t => F t - (F (1 / 2) - Real.log (1 / 2))) (𝓝[>] 0)
      (𝓝 (F 0 - (F (1 / 2) - Real.log (1 / 2)))) :=
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).sub_const _)
  exact not_tendsto_nhds_of_tendsto_atBot hlog _ hfin

/-! ## A6c-C: the conditions against ordinary continuity (decision 5) -/

/-- **Control (the converse of A6c-C fails, junk-continuous kind).** `exp(log x)` at `−1`: the
`log` argument's condition fails (`−1 ≤ 0`), but Lean's reading `exp(Real.log t)` is continuous
there (`Real.log` is `log|·|`). -/
theorem cont_not_cond :
    ContinuousAt (fun t => realValAt t (.exp (.log .x))) (-1) ∧
      ¬ ∀ cd ∈ (Expr.exp (.log .x)).conditions, cd.RealHoldsAt (-1) := by
  refine ⟨?_, fun h => ?_⟩
  · show ContinuousAt (fun t : ℝ => Real.exp (Real.log t)) (-1)
    exact Real.continuous_exp.continuousAt.comp (Real.continuousAt_log (by norm_num))
  · have := h (.logArg .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
    simp [Expr.Cond.RealHoldsAt, realValAt] at this
    linarith

/-- **Control (the converse of A6c-C fails on a whole interval; review U-1).** `exp(log x)` on
`(−2, −1)`: the `log` argument's condition fails at every point, yet Lean's reading is `−t` there, with
the antiderivative `−t²/2`. -/
theorem cont_not_cond_interval :
    (∀ t ∈ Set.Ioo (-2 : ℝ) (-1),
      HasDerivAt (fun s : ℝ => -(s * s) / 2) (realValAt t (.exp (.log .x))) t) ∧
    ∀ t ∈ Set.Ioo (-2 : ℝ) (-1), ¬ ∀ cd ∈ (Expr.exp (.log .x)).conditions, cd.RealHoldsAt t := by
  refine ⟨fun t ht => ?_, fun t ht h => ?_⟩
  · have ht0 : t < 0 := by linarith [ht.2]
    have hv : realValAt t (.exp (.log .x)) = -t := by
      show Real.exp (Real.log t) = -t
      rw [← Real.log_abs, Real.exp_log (abs_pos.2 ht0.ne), abs_of_neg ht0]
    rw [hv]
    have h2 : HasDerivAt (fun s : ℝ => -(s * s) / 2) (-(1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg.div_const 2
    convert h2 using 1
    ring
  · have := h (.logArg .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
    simp [Expr.Cond.RealHoldsAt, realValAt] at this
    linarith [ht.2]

/-- **Control (removable singularities; review U-1: not a counterexample to A6c-C's converse).**
`x·x⁻¹` at `0`: neither the conditions hold nor is Lean's reading continuous there (junk value `0`),
though the mathematical function extends continuously (`→ 1`). So "continuous" read as "the
function extends continuously" is not covered by A6c; removable singularities stay out (§9). -/
theorem removable_not_cont :
    Tendsto (fun t => realValAt t (.mul .x (.inv .x))) (𝓝[≠] 0) (𝓝 1) ∧
      ¬ ContinuousAt (fun t => realValAt t (.mul .x (.inv .x))) 0 ∧
      ¬ ∀ cd ∈ (Expr.mul .x (.inv .x)).conditions, cd.RealHoldsAt 0 := by
  have hv : ∀ t : ℝ, realValAt t (.mul .x (.inv .x)) = t * t⁻¹ := fun _ => rfl
  have hl : Tendsto (fun t => realValAt t (.mul .x (.inv .x))) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hv, mul_inv_cancel₀ ht]
  refine ⟨hl, fun hc => ?_, fun h => ?_⟩
  · have h0 := tendsto_nhds_unique hl (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simp [hv] at h0
  · have := h (.nonzero .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
    simp [Expr.Cond.RealHoldsAt, realValAt] at this

/-! ## Path test: crossing a checked certificate's excluded point (logs) -/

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

theorem x_cond (s : ℝ) : ∀ cd ∈ Expr.x.conditions, cd.RealHoldsAt s := fun cd hcd => by
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd

theorem half_sq_mk (s : ℝ) : ∃ hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ),
    X (s : ℂ) * X (s : ℂ) / 2 = mk (s : ℂ) (fun z : ℂ => z * z / 2) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ) :=
    (analyticAt_id.mul analyticAt_id).div_const
  refine ⟨hA, ?_⟩
  rw [div_eq_iff (two_ne_zero), ← map_ofNat (algebraMap ℂ (M (s : ℂ))) 2]
  show mk _ id _ * mk _ id _ = mk _ _ _ * mk _ (fun _ => (2 : ℂ)) (MeromorphicAt.const 2 _)
  rw [mk_mul, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp only [Pi.mul_apply, id]; ring

/-- The control certificate on `x`'s run: `x²/2 + log x − log 2x` (ADR 0050's `ctlExcl`). -/
def ctlExcl : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral _ _) =>
      checkTowerIntegral o.T o.top
        ⟨Lvl.x o.n * Lvl.x o.n / 2, [((1 : ℚ), Lvl.x o.n), ((-1 : ℚ), 2 * Lvl.x o.n)], []⟩ &&
      decide (2 * Lvl.x o.n ≠ Lvl.x o.n)
  | _ => false

theorem ctlExcl_ok : ctlExcl = true := by decide +kernel

def ctlU {n : ℕ} (a : Lvl n) (s : ℝ) : ℂ := if a = Lvl.x n then (s : ℂ) else 2 * s

/-- **Path test (A6c-R∃ crosses an excluded point).** On `x`'s run with the checked certificate
`x²/2 + log x − log 2x`, `J = ℝ` and `Z = {0}`: every hypothesis of A6c-R∃ holds, and its
antiderivative `F` (on all of `ℝ`, `0` included) equals `t²/2 − log 2` off `0`. A6b's real form
alone is not differentiable at `0` (ADR 0050's `excluded_point_fails`). -/
theorem path_cross_excl : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t ≠ 0, F t = t * t / 2 - Real.log 2 := by
  have hok := ctlExcl_ok
  unfold ctlExcl at hok
  split at hok
  · rename_i rc o h c0 hc0 hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc, hne⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr Set.univ fun s _ => x_cond s
    set c : TowerIntegralCert o.T o.top :=
      ⟨Lvl.x o.n * Lvl.x o.n / 2, [((1 : ℚ), Lvl.x o.n), ((-1 : ℚ), 2 * Lvl.x o.n)], []⟩
    have hV : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) := by
      intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [c, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    have hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ {0}) (fun s hs => φ s hs.1 cu.2) (ctlU cu.2) := by
      intro cu hcu t ht
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl
      · refine ⟨id, analyticAt_id, (hφ t ht.1).2.1, Eventually.of_forall fun s => ?_⟩
        simp [ctlU]
      · refine ⟨fun z => 2 * z, analyticAt_const.mul analyticAt_id, ?_,
          Eventually.of_forall fun s => by simp [ctlU, hne]⟩
        show φ t ht.1 (2 * Lvl.x o.n) = _
        rw [map_mul, map_ofNat, (hφ t ht.1).2.1, ← map_ofNat (algebraMap ℂ (M (t : ℂ))) 2]
        exact mk_mul (t : ℂ) (MeromorphicAt.const 2 _) (MeromorphicAt.id _)
    have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ Set.univ \ {(0 : ℝ)}, ctlU cu.2 s ≠ 0 := by
      intro cu hcu s hs
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.2
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl
      · simpa [ctlU] using hs0
      · simpa [ctlU, hne] using hs0
    obtain ⟨θ', -, F, hF, hFR⟩ := realForm_cross_exists_struct .x rc o h c hc Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => x_cond s) φ hφ htop {0}
      (fun y _ => by
        by_cases hy : y = 0
        · subst hy
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact ht
        · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hy)] with t ht
          exact ht)
      (fun s => (s : ℂ) * s / 2) ctlU (fun _ _ _ => 0) (fun _ _ _ => 0) (Risch.Analytic.A6c.RealRep.restrict hV) hU
      (by simp [c]) hU0 (by simp [c]) (by simp [c])
    refine ⟨rc, o, h, c, hc, F, fun t => hF t trivial, fun t ht => ?_⟩
    rw [hFR t ⟨trivial, ht⟩]
    simp only [realForm, c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ctlU, ↓reduceIte, hne]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      Real.log_mul (by norm_num) (abs_ne_zero.2 ht)]
    simp [Complex.mul_re]
    ring
  · simp at hok



/-! ## Root-sum helpers (copied from ADR 0050's `Test/Kernel/Adr50Roots.lean` and `Test/Adr50.lean`) -/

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

theorem rootArg_const {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 0) {z₀ : ℂ}
    (φ : Lvl n →+* M z₀) (α : ℂ) : rootArg z₀ φ rs α = φ (rs.S.coeff 0) := by
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 0 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, Polynomial.eval_eq_sum_range' (n := 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)), Finset.sum_range_one, pow_zero,
    mul_one, Polynomial.coeff_map, ← CompPoly.CPolynomial.coeff_toPoly]

/-! ## Controls on the generic assembly -/

/-- **Mutant X1, proved false.** A6c-K′ with "no jump" (equal one-sided limits) for every choice
of arguments. The forced-jump data refute it. -/
def NoJump : Prop :=
  ∀ (c : Fin 2 → ℂ) (θ : Fin 2 → ℝ → ℝ),
    (∀ i : Fin 2, ContArg (Set.Ioo (-1) 0) (fun s : ℝ => (s : ℂ)) (θ i) ∧
      ContArg (Set.Ioo 0 1) (fun s : ℝ => (s : ℂ)) (θ i)) →
    (∑ i : Fin 2, c i = 0) →
    ∃ L : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)) (𝓝[<] 0) (𝓝 L) ∧
      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)) (𝓝[>] 0) (𝓝 L)

theorem noJump_false : ¬ NoJump := by
  intro H
  obtain ⟨-, -, hθ⟩ := forced_jump_hyps
  obtain ⟨L, hL, hR⟩ := H ![Complex.I, -Complex.I] ![thL, thR] hθ (by simp [Fin.sum_univ_two])
  obtain ⟨h1, h2⟩ := forced_jump
  have := (tendsto_nhds_unique hL h1).symm.trans (tendsto_nhds_unique hR h2)
  linarith [Real.pi_pos]

/-- **Mutant G1, proved false.** `cross_global` without `f`'s continuity on `J`: `f = 𝟙{0}`,
`R = 0`, `Z = {0}`, `Λ = ⊥` meet every other hypothesis, but `f` has no antiderivative on `ℝ`. -/
def GlobalNoCont : Prop :=
  ∀ {J Z : Set ℝ} (_ : IsOpen J) (_ : IsPreconnected J) {f R : ℝ → ℝ}
    (_ : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) (_ : ∀ t ∈ J \ Z, HasDerivAt R (f t) t)
    (Λ : AddSubgroup ℝ) (_ : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ Λ),
    ∃ F : ℝ → ℝ, ∀ t ∈ J, HasDerivAt F (f t) t

theorem singleton_discrete : ∀ x ∈ (Set.univ : Set ℝ), ∀ᶠ t in 𝓝[≠] x, t ∉ ({0} : Set ℝ) := by
  intro y _
  by_cases hy : y = 0
  · subst hy
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht
  · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hy)] with t ht
    exact ht

theorem globalNoCont_false : ¬ GlobalNoCont := by
  intro H
  let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  obtain ⟨F, hF⟩ := H isOpen_univ isPreconnected_univ (f := f) (R := fun _ => 0)
    singleton_discrete (fun t ht => by
      have ht0 : t ≠ 0 := ht.2
      simpa [f, ht0] using hasDerivAt_const t (0 : ℝ)) ⊥
    (fun z _ _ => ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp⟩)
  -- `F` is constant on each side of `0`, hence near `0`, so `F′(0) = 0 ≠ 1`
  have hl : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt F 0 y := fun y hy => by
    simpa [f, hy.2.ne] using hF y trivial
  have hr : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 y := fun y hy => by
    simpa [f, hy.1.ne'] using hF y trivial
  have hc : ContinuousAt F 0 := (hF 0 trivial).continuousAt
  have hFl : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, F y = F 0 := by
    intro y hy
    have h1 : Tendsto F (𝓝[<] 0) (𝓝 (F y)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with w hw
      exact const_Ioo hl hy hw)
    exact tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hFr : ∀ y ∈ Set.Ioo (0 : ℝ) 1, F y = F 0 := by
    intro y hy
    have h1 : Tendsto F (𝓝[>] 0) (𝓝 (F y)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with w hw
      exact const_Ioo hr hy hw)
    exact tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hloc : F =ᶠ[𝓝 0] fun _ => F 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with y hy
    rcases lt_trichotomy y 0 with h | h | h
    · exact hFl y ⟨hy.1, h⟩
    · rw [h]
    · exact hFr y ⟨h, hy.2⟩
  have h0 := (hF 0 trivial).congr_of_eventuallyEq hloc.symm
  have := h0.unique (hasDerivAt_const 0 (F 0))
  simp [f] at this

/-- **Mutant G2, proved false.** `cross_global` with the jumps' lattice condition dropped: a unit
step `R` (`f = 0`, `Z = {0}`, `Λ = ⊥`) has one-sided limits but `F − R` is not constant. -/
def GlobalNoLattice : Prop :=
  ∀ {J Z : Set ℝ} (_ : IsOpen J) (_ : IsPreconnected J) {f R : ℝ → ℝ} (_ : ContinuousOn f J)
    (_ : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) (_ : ∀ t ∈ J \ Z, HasDerivAt R (f t) t)
    (Λ : AddSubgroup ℝ) (_ : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧
      Tendsto R (𝓝[>] z) (𝓝 Lp)),
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (f t) t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - R t₂) - (F t₁ - R t₁) ∈ Λ

theorem globalNoLattice_false : ¬ GlobalNoLattice := by
  intro H
  let R : ℝ → ℝ := fun t => if 0 < t then 1 else 0
  have hRl : ∀ t < (0 : ℝ), R t = 0 := fun t ht => by simp [R, not_lt.2 ht.le]
  have hRr : ∀ t, (0 : ℝ) < t → R t = 1 := fun t ht => by simp [R, ht]
  obtain ⟨F, hF, hΛ⟩ := H isOpen_univ isPreconnected_univ (f := fun _ => 0) (R := R)
    continuousOn_const singleton_discrete (fun t ht => by
      have ht0 : t ≠ 0 := ht.2
      rcases lt_or_gt_of_ne ht0 with h | h
      · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with y hy using hRl y hy
      · refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h] with y hy using hRr y hy) ⊥
    (fun z _ hz => by
      obtain rfl : z = 0 := hz
      exact ⟨0, 1, tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht using (hRl t ht).symm),
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht using (hRr t ht).symm)⟩)
  have hFc : ∀ a b : ℝ, F a = F b := fun a b =>
    is_const_of_deriv_eq_zero (fun t => (hF t trivial).differentiableAt)
      (fun t => (hF t trivial).deriv) a b
  have := hΛ (-1) ⟨trivial, by norm_num⟩ 1 ⟨trivial, by norm_num⟩
  rw [AddSubgroup.mem_bot, hRl (-1) (by norm_num), hRr 1 (by norm_num), hFc 1 (-1)] at this
  norm_num at this

/-! ## Path test: the vacuous conjugate pair on the run (A6cd-S2's certificate) -/

def PQ (l : List ℚ) : Poly ℚ := CompPoly.CPolynomial.ofArray l.toArray
def PL {n : ℕ} (l : List (Lvl n)) : Poly (Lvl n) := CompPoly.CPolynomial.ofArray l.toArray

/-- `R = z² + 1`, `S = x`: contributes `(Σα)/x = 0`. -/
def rsPair (n : ℕ) : RootSumX n :=
  ⟨PQ [1, 0, 1], PL [Lvl.x n], PQ [1], PQ [0, -1/2], PL [1], Lvl.x n, 0, 1, PL [0, 1], 0⟩

/-- The run's certificate on `x` (`v = x²/2`, nothing else) with `rsPair` added, checked, and the
facts about `rsPair` the test reads. -/
def ctlPairX : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      checkTowerIntegral o.T o.top ⟨c.v, c.logs, rsPair o.n :: c.roots⟩ &&
      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty &&
      decide ((rsPair o.n).R.natDegree = 2) && decide ((rsPair o.n).R.coeff 0 = 1) &&
      decide ((rsPair o.n).R.coeff 1 = 0) && decide ((rsPair o.n).R.coeff 2 = 1) &&
      decide ((rsPair o.n).S.natDegree = 0) && decide ((rsPair o.n).S.coeff 0 = Lvl.x o.n)
  | _ => false

theorem ctlPairX_ok : ctlPairX = true := by decide +kernel

theorem I_ne_negI : Complex.I ≠ -Complex.I := by
  intro h; have := congrArg Complex.im h; simp at this; norm_num at this

/-- The arguments of `t` keyed by the root: on the left `π` at `i`, `−π` at `−i`. -/
def thJ (α : ℂ) (s : ℝ) : ℝ := if s < 0 then (if 0 < α.im then Real.pi else -Real.pi) else 0

theorem contArg_thJ (α : ℂ) :
    ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (thJ α) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hs0 : s ≠ 0 := hs.2
    rcases lt_or_gt_of_ne hs0 with h | h
    · refine ((continuousAt_const (y := thJ α s)).congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [thJ, h, show y < 0 from hy]
    · refine ((continuousAt_const (y := thJ α s)).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [thJ, not_lt.2 h.le, not_lt.2 (le_of_lt (show 0 < y from hy))]
  · have hs0 : s ≠ 0 := hs.2
    rcases lt_or_gt_of_ne hs0 with h | h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
      by_cases ha : 0 < α.im
      · simp only [thJ, h, ha, ↓reduceIte]; rw [Complex.exp_pi_mul_I]; push_cast; ring
      · simp only [thJ, h, ha, ↓reduceIte]; push_cast
        rw [neg_mul (Real.pi : ℂ) Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
      simp [thJ, not_lt.2 h.le]

/-- The pair's data on the run: the run, the checked certificate, a family of maps, and every
representative. -/
theorem pair_data : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),
    (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
    (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = Expr.x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
    RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧
    c.logs = [] ∧ c.roots = [rsPair o.n] ∧ rootsC (rsPair o.n) = {Complex.I, -Complex.I} ∧
    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (Set.univ \ {0})
      (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (fun s => (s : ℂ))) := by
  have hok := ctlPairX_ok
  unfold ctlPairX at hok
  split at hok
  · rename_i rc o h c0 hc0 hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hv⟩, hl⟩, hro⟩, hd⟩, h0⟩, h1⟩, h2⟩, hSd⟩, hS0⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr Set.univ fun s _ => x_cond s
    have hroots := Risch.Analytic.TestsA6c.rootsC_quad (rsPair o.n) 1 hd h0 h1 h2 Complex.I
      (-Complex.I) I_ne_negI (by rw [Complex.I_sq]; push_cast; ring)
      (by rw [neg_sq, Complex.I_sq]; push_cast; ring)
    refine ⟨rc, o, h, _, hc, φ, hφ, htop, ?_, hl, by simp [hro], hroots, ?_⟩
    · intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [hv, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    · intro rs hrs α _ t ht
      simp only [hro, List.mem_singleton] at hrs
      subst hrs
      refine ⟨id, analyticAt_id, ?_, Eventually.of_forall fun _ => rfl⟩
      show rootArg (t : ℂ) (φ t ht.1) (rsPair o.n) α = _
      rw [rootArg_const _ hSd, hS0, (hφ t ht.1).2.1]
      rfl
  · simp at hok

/-- The pair's real form: `t²/2 − 2π` on the left, `t²/2` on the right. -/
theorem pair_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hl : c.logs = []) (hr : c.roots = [rsPair n]) (hR : rootsC (rsPair n) = {Complex.I, -Complex.I})
    (t : ℝ) : realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
      (fun _ α s => thJ α s) t = t * t / 2 - (if t < 0 then 2 * Real.pi else 0) := by
  simp only [realForm, hl, hr, hR, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    add_zero]
  rw [Finset.sum_pair I_ne_negI]
  have hI : thJ Complex.I t = if t < 0 then Real.pi else 0 := by simp [thJ]
  have hnI : thJ (-Complex.I) t = if t < 0 then -Real.pi else 0 := by
    simp [thJ, show ¬ (0 : ℝ) < -1 by norm_num]
  simp only [hI, hnI, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
  by_cases ht : t < 0
  · simp only [ht, ↓reduceIte]; norm_num; ring
  · simp only [ht, ↓reduceIte]; norm_num; ring

/-- **Mutant R1, proved false.** A6c-S∀ with the jump lattice read with `Re α` for `Im α`. -/
def CrossRe : Prop :=
  ∀ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (_ : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (_ : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2))
    (_ : c.logs = [])
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (Set.univ \ {0})
      (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (fun s => (s : ℂ)))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (θ rs α)),
    ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t₁ ∈ Set.univ \ {(0 : ℝ)}, ∀ t₂ ∈ Set.univ \ {(0 : ℝ)}, ∃ k : RootSumX o.n → ℂ → ℤ,
        (F t₂ - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ t₂) -
          (F t₁ - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ t₁)
          = -(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.re).sum

/-- Any antiderivative of `t` changes by `0` between `−1` and `1`. -/
theorem antideriv_x_sym {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (realValAt t .x) t) :
    F 1 - F (-1) = 0 := by
  have hG : ∀ t, HasDerivAt (fun s => F s - s * s / 2) 0 t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => s * s / 2) t t := by
      have := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
      simpa [two_mul] using this
    have := (hF t).sub h2
    rwa [show realValAt t .x = t from rfl, sub_self] at this
  have := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 (-1)
  linarith

theorem crossRe_false : ¬ CrossRe := by
  intro H
  obtain ⟨rc, o, h, c, hc, φ, hφ, -, hV, hl, hr, hR, hS⟩ := pair_data
  obtain ⟨F, hF, hΛ⟩ := H rc o h c hc φ hφ (fun _ α s => thJ α s) hV hl hS
    (fun _ _ α _ _ => contArg_thJ α)
  obtain ⟨k, hk⟩ := hΛ (-1) ⟨trivial, by norm_num⟩ 1 ⟨trivial, by norm_num⟩
  rw [pair_form c hl hr hR, pair_form c hl hr hR] at hk
  simp only [hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hR,
    Finset.sum_pair I_ne_negI, Complex.I_re, Complex.neg_re, neg_zero, mul_zero] at hk
  have := antideriv_x_sym hF
  norm_num at hk
  linarith [Real.pi_pos]

/-- **Path test (A6c-S∀/S∃ on root slots).** For the pair's certificate on the run, with the
arguments `thJ` (continuous on `ℝ \ {0}`, jumping across `0`): A6c-S∀ gives an antiderivative `F`
of `t` on `ℝ` with `(F − G_ℝ)(1) − (F − G_ℝ)(−1) = −2π`, the jump of `G_ℝ`, an element of
`−2π·(ℤ·Im i + ℤ·Im(−i))`; and A6c-S∃ re-chooses the arguments so that `G_ℝ` is `F − C` off `0`.
A statement that every `θ` works (mutant R2) is false: `G_ℝ` with `thJ` jumps by `2π`. -/
theorem path_cross_pair : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      (F 1 - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
          (fun _ α s => thJ α s) 1) -
        (F (-1) - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
          (fun _ α s => thJ α s) (-1)) = -(2 * Real.pi)) ∧
    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
        θ' t) ∧
    ¬ ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
        (fun _ α s => thJ α s) t := by
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hV, hl, hr, hR, hS⟩ := pair_data
  have hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ {0}) (fun s hs => φ s hs.1 cu.2)
      ((fun _ _ => 0 : Lvl o.n → ℝ → ℂ) cu.2) := by simp [hl]
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.univ \ {(0 : ℝ)}, (s : ℂ) ≠ 0 :=
    fun _ _ _ _ s hs => by exact_mod_cast hs.2
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (thJ α) := fun _ _ α _ _ => contArg_thJ α
  refine ⟨rc, o, h, c, hc, ?_, ?_, ?_⟩
  · obtain ⟨F, hF, -, -⟩ := realForm_cross_struct .x rc o h c hc Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => x_cond s) φ hφ htop {0} singleton_discrete
      (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
      (fun _ α s => thJ α s) (Risch.Analytic.A6c.RealRep.restrict hV) hU hS (by simp [hl]) hS0 hθ
    refine ⟨F, fun t => hF t trivial, ?_⟩
    rw [pair_form c hl hr hR, pair_form c hl hr hR]
    have := antideriv_x_sym (fun t => hF t trivial)
    norm_num
    linarith
  · obtain ⟨θ', hθ', F, hF, hFR⟩ := realForm_cross_exists_struct .x rc o h c hc Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => x_cond s) φ hφ htop {0} singleton_discrete
      (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
      (fun _ α s => thJ α s) (Risch.Analytic.A6c.RealRep.restrict hV) hU hS (by simp [hl]) hS0 hθ
    exact ⟨θ', hθ', F, fun t => hF t trivial, fun t ht => hFR t ⟨trivial, ht⟩⟩
  · rintro ⟨F, hF, hFR⟩
    have h1 := hFR 1 one_ne_zero
    have h2 := hFR (-1) (by norm_num)
    rw [pair_form c hl hr hR] at h1 h2
    have := antideriv_x_sym hF
    norm_num at h1 h2
    linarith [Real.pi_pos]


/-! ## A repeated root sum (review item: D-G keys arguments by value) -/

/-- The run's certificate on `x` with `rsPair` added **twice**, checked. -/
def ctlPair2X : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      checkTowerIntegral o.T o.top ⟨c.v, c.logs, rsPair o.n :: rsPair o.n :: c.roots⟩ &&
      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty &&
      decide ((rsPair o.n).R.natDegree = 2) && decide ((rsPair o.n).R.coeff 0 = 1) &&
      decide ((rsPair o.n).R.coeff 1 = 0) && decide ((rsPair o.n).R.coeff 2 = 1) &&
      decide ((rsPair o.n).S.natDegree = 0) && decide ((rsPair o.n).S.coeff 0 = Lvl.x o.n)
  | _ => false

theorem ctlPair2X_ok : ctlPair2X = true := by decide +kernel

/-- The doubled pair's real form: the shared arguments count twice, `t²/2 − 4π` on the left. -/
theorem pair2_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hl : c.logs = []) (hr : c.roots = [rsPair n, rsPair n])
    (hR : rootsC (rsPair n) = {Complex.I, -Complex.I}) (t : ℝ) :
    realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
      (fun _ α s => thJ α s) t = t * t / 2 - (if t < 0 then 4 * Real.pi else 0) := by
  simp only [realForm, hl, hr, hR, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    add_zero]
  rw [Finset.sum_pair I_ne_negI]
  have hI : thJ Complex.I t = if t < 0 then Real.pi else 0 := by simp [thJ]
  have hnI : thJ (-Complex.I) t = if t < 0 then -Real.pi else 0 := by
    simp [thJ, show ¬ (0 : ℝ) < -1 by norm_num]
  simp only [hI, hnI, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
  by_cases ht : t < 0
  · simp only [ht, ↓reduceIte]; norm_num; ring
  · simp only [ht, ↓reduceIte]; norm_num; ring

/-- **Control (a repeated root sum).** On the run's tower with `rsPair` listed twice, both entries
share one argument per root (D-G keys `θ` by `(rs, α)`), so with `thJ` the real form jumps by `4π`
at `0`. A6c-S∀ applies: between `−1` and `1`, `F − G_ℝ` changes by `−4π`, which the list formula
reaches only with the multiplicity (`−2π·2·(k_i − k_{−i})`, the root `i` and `−i` each counted twice);
and A6c-S∃ still re-chooses the shared arguments. -/
theorem path_cross_pair2 : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    c.roots = [rsPair o.n, rsPair o.n] ∧
    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      (F 1 - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
          (fun _ α s => thJ α s) 1) -
        (F (-1) - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
          (fun _ α s => thJ α s) (-1)) = -(4 * Real.pi)) ∧
    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧
      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
        θ' t) := by
  have hok := ctlPair2X_ok
  unfold ctlPair2X at hok
  split at hok
  · rename_i rc o h c0 hc0 hr0
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hv⟩, hl⟩, hro⟩, hd⟩, h0⟩, h1⟩, h2⟩, hSd⟩, hS0⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr0 Set.univ fun s _ => x_cond s
    have hR := rootsC_quad (rsPair o.n) 1 hd h0 h1 h2 Complex.I (-Complex.I) I_ne_negI
      (by rw [Complex.I_sq]; push_cast; ring) (by rw [neg_sq, Complex.I_sq]; push_cast; ring)
    set c : TowerIntegralCert o.T o.top := ⟨c0.v, c0.logs, rsPair o.n :: rsPair o.n :: c0.roots⟩
    have hcl : c.logs = [] := hl
    have hcr : c.roots = [rsPair o.n, rsPair o.n] := by simp [c, hro]
    have hV : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) := by
      intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [c, hv, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (Set.univ \ {0})
        (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (fun s => (s : ℂ)) := by
      intro rs hrs α _ t ht
      simp only [hcr, List.mem_cons, or_self, List.not_mem_nil, or_false] at hrs
      subst hrs
      refine ⟨id, analyticAt_id, ?_, Eventually.of_forall fun _ => rfl⟩
      show rootArg (t : ℂ) (φ t ht.1) (rsPair o.n) α = _
      rw [rootArg_const _ hSd, hS0, (hφ t ht.1).2.1]
      rfl
    have hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ {0}) (fun s hs => φ s hs.1 cu.2)
        ((fun _ _ => 0 : Lvl o.n → ℝ → ℂ) cu.2) := by simp [hcl]
    have hS0' : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.univ \ {(0 : ℝ)}, (s : ℂ) ≠ 0 :=
      fun _ _ _ _ s hs => by exact_mod_cast hs.2
    have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (thJ α) :=
      fun _ _ α _ _ => contArg_thJ α
    refine ⟨rc, o, h, c, hc, hcr, ?_, ?_⟩
    · obtain ⟨F, hF, -, -⟩ := realForm_cross_struct .x rc o h c hc Set.univ isOpen_univ
        isPreconnected_univ (fun s _ => x_cond s) φ hφ htop {0} singleton_discrete
        (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
        (fun _ α s => thJ α s) (Risch.Analytic.A6c.RealRep.restrict hV) hU hS (by simp [hcl]) hS0' hθ
      refine ⟨F, fun t => hF t trivial, ?_⟩
      rw [pair2_form c hcl hcr hR, pair2_form c hcl hcr hR]
      have := antideriv_x_sym (fun t => hF t trivial)
      norm_num
      linarith
    · obtain ⟨θ', hθ', F, hF, hFR⟩ := realForm_cross_exists_struct .x rc o h c hc Set.univ
        isOpen_univ isPreconnected_univ (fun s _ => x_cond s) φ hφ htop {0} singleton_discrete
        (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))
        (fun _ α s => thJ α s) (Risch.Analytic.A6c.RealRep.restrict hV) hU hS (by simp [hcl]) hS0' hθ
      exact ⟨θ', hθ', F, fun t => hF t trivial, fun t ht => hFR t ⟨trivial, ht⟩⟩
  · simp at hok

/-! ## An even-order zero (`m = 2`): no forced jump -/

theorem ord_sq_zero : meromorphicOrderAt (fun z : ℂ => z ^ 2) 0 = 2 := by
  have h := (meromorphicOrderAt_eq_int_iff (x := (0 : ℂ)) (n := 2)
    ((MeromorphicAt.id 0).pow 2)).2 ⟨fun _ => 1, analyticAt_const, one_ne_zero,
      Eventually.of_forall fun z => by simp⟩
  exact_mod_cast h

/-- **Test (an even-order zero).** `U₁ = U₂ = z²` (order `2` at `0`), `c = (i, −i)`, `f = 0`,
`V = 0`: A6c-K′'s hypotheses hold with the arguments `0` on both sides (`t² > 0` off `0`; the left
side's factor is `exp(2πi) = 1`, `side_factor_left` with `m` even), and the real form has equal
one-sided limits: no jump, `k = 0` works. Exercises A6c-K′ with `m = 2`. -/
theorem even_order_no_jump :
    ∃ Lm Lp : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re * Real.log ‖((t : ℂ)) ^ 2‖ -
          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im * (fun _ => (0 : ℝ)) t)) (𝓝[<] 0) (𝓝 Lm) ∧
      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re * Real.log ‖((t : ℂ)) ^ 2‖ -
          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im * (fun _ => (0 : ℝ)) t)) (𝓝[>] 0) (𝓝 Lp) ∧
      Lm = Lp := by
  have hU : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      MeromorphicAt ((fun _ z => z ^ 2 : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ∧
        meromorphicOrderAt ((fun _ z => z ^ 2 : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ≠ ⊤ :=
    fun _ _ => ⟨(MeromorphicAt.id _).pow 2, by
      simp only [Complex.ofReal_zero]; rw [ord_sq_zero]; exact WithTop.coe_ne_top⟩
  have hca : ∀ I : Set ℝ, (∀ s ∈ I, s ≠ 0) →
      ContArg I (fun s : ℝ => ((s : ℂ)) ^ 2) (fun _ => 0) := fun I hI =>
    ⟨continuousOn_const, fun s hs => by
      show ((s : ℂ)) ^ 2 = (‖((s : ℂ)) ^ 2‖ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg s)]
      simp⟩
  obtain ⟨Lm, Lp, hLm, hLp, -⟩ := cross_real (Finset.univ : Finset (Fin 2))
    (![Complex.I, -Complex.I]) (f := fun _ => 0) (Vc := fun _ => 0)
    analyticAt_const (MeromorphicAt.const 0 _) hU
    (Eventually.of_forall fun z => by simp [Fin.sum_univ_two])
    (fun _ => 0) (Eventually.of_forall fun _ => rfl) (fun _ t => ((t : ℂ)) ^ 2)
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ => fun _ => 0)
    (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)
    (fun _ _ _ => hca _ fun s hs => hs.2.ne) (fun _ _ _ => hca _ fun s hs => hs.1.ne')
  refine ⟨Lm, Lp, hLm, hLp, ?_⟩
  -- the real form is identically `0`: `Re(±i) = 0` and the arguments are `0`
  have h0 : ∀ t : ℝ, ((0 : ℂ)).re + ∑ i : Fin 2,
      (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re * Real.log ‖((t : ℂ)) ^ 2‖ -
        ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im * (fun _ => (0 : ℝ)) t) = 0 := fun t => by
    simp [Fin.sum_univ_two]
  simp only [h0] at hLm hLp
  exact (tendsto_nhds_unique tendsto_const_nhds hLm).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds hLp)

/-! ## The jump lattice: multiplicity and exactness (the lead's U-2) -/

theorem jumpHom_pair {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hR : rootsC (rsPair n) = {Complex.I, -Complex.I}) (j : ℕ) (hr : c.roots = List.replicate j (rsPair n))
    (k : RootSumX n → ℂ → ℤ) :
    jumpHom c k = -(2 * Real.pi) * (j * ((k (rsPair n) Complex.I : ℝ) - k (rsPair n) (-Complex.I))) := by
  simp only [jumpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hr, hR, Finset.sum_pair I_ne_negI,
    Complex.I_im, Complex.neg_im, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  ring

/-- **Control (multiplicity in the lattice).** With `R = z² + 1`, `S = x` listed once, `2π` is in the
jump lattice; listed twice (the same root sum, one shared argument per root), it is not, and `4π` is.
With `jump_exact`, this is what a lattice without multiplicities would get wrong. -/
theorem lattice_multiplicity : ∃ (o : RepOut),
    let c1 : TowerIntegralCert o.T o.top := ⟨0, [], [rsPair o.n]⟩
    let c2 : TowerIntegralCert o.T o.top := ⟨0, [], [rsPair o.n, rsPair o.n]⟩
    2 * Real.pi ∈ jumpLattice c1 ∧ 2 * Real.pi ∉ jumpLattice c2 ∧ 4 * Real.pi ∈ jumpLattice c2 := by
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hV, hl, hr, hR, hS⟩ := pair_data
  refine ⟨o, ?_⟩
  intro c1 c2
  let k : RootSumX o.n → ℂ → ℤ := fun _ α => if α = Complex.I then 0 else 1
  have hk1 : k (rsPair o.n) Complex.I = 0 := by simp [k]
  have hk2 : k (rsPair o.n) (-Complex.I) = 1 := by simp [k, I_ne_negI.symm]
  refine ⟨⟨k, ?_⟩, ?_, ⟨k, ?_⟩⟩
  · rw [jumpHom_pair c1 hR 1 rfl, hk1, hk2]; push_cast; ring
  · rintro ⟨k', hk'⟩
    rw [jumpHom_pair c2 hR 2 rfl] at hk'
    push_cast at hk'
    have h0 : (2 * Real.pi) * (2 * ((k' (rsPair o.n) Complex.I : ℝ) -
        k' (rsPair o.n) (-Complex.I)) + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith [Real.pi_pos]
    · have h2 : 2 * (k' (rsPair o.n) Complex.I - k' (rsPair o.n) (-Complex.I)) + 1 = 0 := by
        exact_mod_cast h
      omega
  · rw [jumpHom_pair c2 hR 2 rfl, hk1, hk2]; push_cast; ring

/-- **Test (exactness on the run).** On `path_cross_pair`'s data, `G_ℝ` with `thJ` jumps at `0`
(`t²/2 − 2π` on the left, `t²/2` on the right); `jump_exact` with `λ = −2π ∈ jumpLattice c` shifts the
right side so that the real form is `t²/2 − 2π` on both sides near `0`. -/
theorem exact_removes_jump : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
        ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
        realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ' t =
          t * t / 2 - 2 * Real.pi := by
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hV, hl, hr, hR, hS⟩ := pair_data
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ContArg (Set.univ \ {0}) (fun s : ℝ => (s : ℂ)) (thJ α) := fun _ _ α _ _ => contArg_thJ α
  have hmem : -(2 * Real.pi) ∈ jumpLattice c := by
    refine ⟨fun _ α => if α = Complex.I then 1 else 0, ?_⟩
    rw [jumpHom_pair c hR 1 (by simpa using hr)]
    simp [I_ne_negI.symm]
  obtain ⟨θ', hθ', ε, hε, hright, hleft⟩ := jump_exact isOpen_univ singleton_discrete c
    (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) (fun _ α s => thJ α s) hθ
    trivial rfl hmem
  refine ⟨rc, o, h, c, hc, θ', hθ', ε, hε, fun t ht ht0 => ?_⟩
  rcases lt_or_gt_of_ne ht0 with h1 | h1
  · rw [hleft t ⟨by linarith [ht.1], h1⟩, pair_form c hl hr hR]
    simp [h1]
  · rw [hright t ⟨h1, by linarith [ht.2]⟩, pair_form c hl hr hR]
    simp [not_lt.2 h1.le]
    ring

/-! ## An even-order zero with a nonzero real form (the lead's N-2) -/

theorem ord_sqI_zero : meromorphicOrderAt (fun z : ℂ => z ^ 2 * (z + Complex.I)) 0 = 2 := by
  have hm : MeromorphicAt (fun z : ℂ => z ^ 2 * (z + Complex.I)) 0 :=
    ((MeromorphicAt.id 0).pow 2).mul ((MeromorphicAt.id 0).add (MeromorphicAt.const Complex.I 0))
  have h := (meromorphicOrderAt_eq_int_iff (x := (0 : ℂ)) (n := 2) hm).2
    ⟨fun z => z + Complex.I, (analyticAt_id.add analyticAt_const), by simp,
      Eventually.of_forall fun z => by norm_num [zpow_two, sq]⟩
  exact_mod_cast h

theorem contArg_sq0 {I : Set ℝ} :
    ContArg I (fun s : ℝ => (s : ℂ) ^ 2) (fun _ => 0) := by
  refine ⟨continuousOn_const, fun s _ => ?_⟩
  show (s : ℂ) ^ 2 = (‖(s : ℂ) ^ 2‖ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp

theorem contArg_sqI {I : Set ℝ} :
    ContArg I (fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I))
      (fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)) := by
  refine ⟨fun s _ => ?_, fun s hs => ?_⟩
  · exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + Complex.I)
      (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff]))
      (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  · have hpol : (s : ℂ) + Complex.I =
        (‖(s : ℂ) + Complex.I‖ : ℂ) * Complex.exp (Complex.arg ((s : ℂ) + Complex.I) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    show (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I) =
      (‖(s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)‖ : ℂ) *
        Complex.exp ((Complex.arg ((s : ℂ) + Complex.I) : ℂ) * Complex.I)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    conv_lhs => rw [hpol]
    ring

/-- **Test (an even-order zero, nonzero real form).** `U₁ = z²`, `U₂ = z²·(z + i)` (both of order
`2` at `0`), `c = (i, −i)`, `f = −i/(z + i)` (analytic at `0`), `V = 0`. With the arguments `0` and
`arg(t + i)`, A6c-K′'s hypotheses hold on both sides; the real form is `arg(t + i) = π/2 − arctan t`
(nonzero, continuous across `0`): its one-sided limits are both `π/2`. -/
theorem even_order_nonzero :
    ∃ Lm Lp : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re *
          Real.log ‖(![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :
            Fin 2 → ℝ → ℂ) i t‖ -
          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im *
            (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i t))
        (𝓝[<] 0) (𝓝 Lm) ∧
      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,
        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re *
          Real.log ‖(![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :
            Fin 2 → ℝ → ℂ) i t‖ -
          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im *
            (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i t))
        (𝓝[>] 0) (𝓝 Lp) ∧
      Lm = Real.pi / 2 ∧ Lp = Real.pi / 2 := by
  let U : Fin 2 → ℂ → ℂ := ![fun z => z ^ 2, fun z => z ^ 2 * (z + Complex.I)]
  have hU : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MeromorphicAt (U i) ((0 : ℝ) : ℂ) ∧
      meromorphicOrderAt (U i) ((0 : ℝ) : ℂ) ≠ ⊤ := by
    intro i _
    fin_cases i
    · refine ⟨(show MeromorphicAt (fun z : ℂ => z ^ 2) _ from (MeromorphicAt.id _).pow 2), ?_⟩
      show meromorphicOrderAt (fun z : ℂ => z ^ 2) ((0 : ℝ) : ℂ) ≠ ⊤
      rw [Complex.ofReal_zero, ord_sq_zero]; exact WithTop.coe_ne_top
    · refine ⟨(show MeromorphicAt (fun z : ℂ => z ^ 2 * (z + Complex.I)) _ from
        ((MeromorphicAt.id _).pow 2).mul ((MeromorphicAt.id _).add (MeromorphicAt.const _ _))), ?_⟩
      show meromorphicOrderAt (fun z : ℂ => z ^ 2 * (z + Complex.I)) ((0 : ℝ) : ℂ) ≠ ⊤
      rw [Complex.ofReal_zero, ord_sqI_zero]; exact WithTop.coe_ne_top
  have hside : ∀ I : Set ℝ, ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im ≠ 0 →
      ContArg I ((![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :
        Fin 2 → ℝ → ℂ) i)
        ((![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i) := by
    intro I i _ _
    fin_cases i
    · exact contArg_sq0
    · exact contArg_sqI
  -- the identity: `−i/(z + i) = i·(2/z) − i·(2/z + 1/(z + i))` near `0`, punctured
  have hid : (fun z : ℂ => -Complex.I * (z + Complex.I)⁻¹) =ᶠ[𝓝[≠] ((0 : ℝ) : ℂ)]
      fun z => deriv (fun _ => (0 : ℂ)) z + ∑ i : Fin 2, (![Complex.I, -Complex.I] : Fin 2 → ℂ) i *
        logDeriv (U i) z := by
    have hne : ∀ᶠ z in 𝓝[≠] ((0 : ℝ) : ℂ), z ≠ 0 ∧ z + Complex.I ≠ 0 := by
      have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z + Complex.I ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (by rw [Complex.ofReal_zero]; exact h1)]
        with z hz h2
      exact ⟨by simpa using hz, h2⟩
    filter_upwards [hne] with z ⟨hz, hzi⟩
    have hd1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have hd2 : HasDerivAt (fun z : ℂ => z ^ 2 * (z + Complex.I))
        (2 * z * (z + Complex.I) + z ^ 2 * 1) z :=
      hd1.mul ((hasDerivAt_id' z).add_const Complex.I)
    simp only [Fin.sum_univ_two, U, Matrix.cons_val_zero, Matrix.cons_val_one,
      logDeriv_apply, hd1.deriv, hd2.deriv, deriv_const]
    field_simp
    ring
  obtain ⟨Lm, Lp, hLm, hLp, -⟩ := cross_real (Finset.univ : Finset (Fin 2))
    (![Complex.I, -Complex.I]) (f := fun z => -Complex.I * (z + Complex.I)⁻¹) (Vc := fun _ => 0)
    ((analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv (by simp))))
    (MeromorphicAt.const 0 _) hU hid (fun _ => 0) (Eventually.of_forall fun _ => rfl)
    (![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)])
    (fun i _ => Eventually.of_forall fun s => by fin_cases i <;> rfl)
    (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)])
    (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num) (hside _) (hside _)
  -- the real form is `arg(t + i)`, continuous: both limits are `π/2`
  have hform : ∀ t : ℝ, ((0 : ℂ)).re + ∑ i : Fin 2,
      (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re *
        Real.log ‖(![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :
          Fin 2 → ℝ → ℂ) i t‖ -
        ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im *
          (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i t) =
      Complex.arg ((t : ℂ) + Complex.I) := fun t => by
    simp [Fin.sum_univ_two]
  have hc : ContinuousAt (fun t : ℝ => Complex.arg ((t : ℂ) + Complex.I)) 0 :=
    ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + Complex.I)
      (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff]))
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  have h0 : Complex.arg (((0 : ℝ) : ℂ) + Complex.I) = Real.pi / 2 := by simp
  have hLm' := hLm
  have hLp' := hLp
  simp only [hform] at hLm' hLp'
  refine ⟨Lm, Lp, hLm, hLp, ?_, ?_⟩
  · rw [← h0]; exact tendsto_nhds_unique hLm' (hc.tendsto.mono_left nhdsWithin_le_nhds)
  · rw [← h0]; exact tendsto_nhds_unique hLp' (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-! ## Path test: the headline on a run's own certificate (non-vacuity of A6c-R∃) -/

def isX : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty
  | _ => false

theorem isX_ok : isX = true := by decide +kernel

/-- **Path test (A6c-R∃, the headline, with `hr`).** `integrateExpr x`'s own `integral` answer on
`J = ℝ`, `Z = ∅`: every hypothesis is met, and the antiderivative is the real form `t²/2`. -/
theorem path_x_headline : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr .x = .ran rc o h (.integral c hc) ∧
    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ, ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧
      ∀ t, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0) θ' t ∧
        F t = t * t / 2 := by
  have hok := isX_ok
  unfold isX at hok
  split at hok
  · rename_i rc o h c hc hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    obtain ⟨⟨hv, hl⟩, hro⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c hc hr Set.univ fun s _ => x_cond s
    have hV : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) := by
      intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [hv, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    obtain ⟨θ', -, F, hF, hFR⟩ := realForm_cross_exists .x rc o h c hc hr Set.univ isOpen_univ
      isPreconnected_univ (fun s _ => x_cond s) φ hφ htop ∅ (fun _ _ => Eventually.of_forall
        fun _ h => h) (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ _ => 0) (Risch.Analytic.A6c.RealRep.restrict hV) (by simp [hl]) (by simp [hro]) (by simp [hl]) (by simp [hro])
      (by simp [hro])
    refine ⟨rc, o, h, c, hc, hr, θ', F, fun t => hF t trivial, fun t => ?_⟩
    have h1 := hFR t ⟨trivial, fun h => h⟩
    refine ⟨h1, ?_⟩
    rw [h1]
    simp only [realForm, hl, hro, List.map_nil, List.sum_nil, add_zero]
    simp [Complex.mul_re]
  · simp at hok

end Risch.Analytic.TestsA6c

#print axioms Risch.Analytic.A6c.cross_local
#print axioms Risch.Analytic.A6c.cross_real
#print axioms Risch.Analytic.A6c.cross_global
#print axioms Risch.Analytic.A6c.cross_exists_shift
#print axioms Risch.Analytic.A6c.integrand_continuousOn
#print axioms Risch.Analytic.A6c.realForm_cross_struct
#print axioms Risch.Analytic.A6c.realForm_cross
#print axioms Risch.Analytic.A6c.realForm_cross_exists_struct
#print axioms Risch.Analytic.A6c.realForm_cross_exists
#print axioms Risch.Analytic.A6c.contArg_exists_open
#print axioms Risch.Analytic.A6c.exclSet_discrete
#print axioms Risch.Analytic.A6c.cross_reps_exist
#print axioms Risch.Analytic.A6c.realForm_cross_unconditional
#print axioms Risch.Analytic.A6c.antideriv_unique
#print axioms Risch.Analytic.A6c.cross_integral
#print axioms Risch.Analytic.TestsA6c.crossK_needs_analytic
#print axioms Risch.Analytic.TestsA6c.forced_jump
#print axioms Risch.Analytic.TestsA6c.forced_jump_hyps
#print axioms Risch.Analytic.TestsA6c.no_antideriv_inv
#print axioms Risch.Analytic.TestsA6c.cont_not_cond
#print axioms Risch.Analytic.TestsA6c.removable_not_cont
#print axioms Risch.Analytic.TestsA6c.cont_not_cond_interval
#print axioms Risch.Analytic.TestsA6c.path_cross_excl
#print axioms Risch.Analytic.TestsA6c.noJump_false
#print axioms Risch.Analytic.TestsA6c.globalNoCont_false
#print axioms Risch.Analytic.TestsA6c.globalNoLattice_false
#print axioms Risch.Analytic.TestsA6c.crossRe_false
#print axioms Risch.Analytic.TestsA6c.path_cross_pair
#print axioms Risch.Analytic.TestsA6c.path_x_headline
#print axioms Risch.Analytic.TestsA6c.lattice_multiplicity
#print axioms Risch.Analytic.TestsA6c.exact_removes_jump
#print axioms Risch.Analytic.TestsA6c.even_order_nonzero
#print axioms Risch.Analytic.A6c.jump_exact
#print axioms Risch.Analytic.A6c.realForm_cross_integral
#print axioms Risch.Analytic.TestsA6c.path_cross_pair2
#print axioms Risch.Analytic.TestsA6c.even_order_no_jump
