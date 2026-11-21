/-! # ADR 0050 (stage A6b): tests (draft v1)

Sanity tests of D-V and D-θ; path tests through the runs on `x` (a `v`-only answer), `1/(2x)` on
the negative axis (a log term with coefficient `1/2`, read as `log|x|`) and `1/x` (A6b-NV); and the
negative controls: an isolated wrong value, an excluded point inside `J`, and the mutated
statement without the values' nonvanishing, proved false. The root-sum path tests (a non-real pair,
real roots) and the discontinuous-argument control are in `KernelA6b*.lean`. -/

noncomputable section

namespace Risch.Analytic.TestsA6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Shared helpers -/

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

/-- The run's maps read `x` as `X`, represented by `s ↦ s`. -/
theorem rr_x {e : Expr} {o : RepOut} {J : Set ℝ} (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    RealRep J (fun s hs => φ s hs (Lvl.x o.n)) (fun s => (s : ℂ)) := fun t ht =>
  ⟨id, analyticAt_id, (hφ t ht).2.1, Eventually.of_forall fun _ => rfl⟩

/-- `0` is represented by `0`. -/
theorem rr_zero {n : ℕ} {J : Set ℝ} (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ))) :
    RealRep J (fun s hs => φ s hs 0) (fun _ => 0) := fun t ht =>
  ⟨fun _ => 0, analyticAt_const, by show φ t ht 0 = _; rw [map_zero]; rfl,
    Eventually.of_forall fun _ => rfl⟩

/-- A function continuous at `t` that a function differs from at `t` only is not continuous. -/
theorem not_continuousAt_of_punct {F G : ℝ → ℝ} {t : ℝ} (hG : ContinuousAt G t)
    (hFG : F =ᶠ[𝓝[≠] t] G) (hne : F t ≠ G t) : ¬ ContinuousAt F t := fun hF =>
  hne (eq_of_punctured t hF hG hFG)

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

/-! ## D-V: sanity tests -/

/-- **Honest.** `s ↦ s` represents `X` on `ℝ`. -/
theorem realRep_X : RealRep Set.univ (fun s _ => X (s : ℂ)) (fun s => (s : ℂ)) :=
  fun _ _ => ⟨id, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩

/-- **D-V is not trivial.** `0` does not represent `X` (the germ clause matters; mutant V2). -/
theorem not_realRep_zero : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) (fun _ => 0) := by
  intro h
  obtain ⟨g, hg, he, hev⟩ := h 1 trivial
  have h1 := (eq_nhds_of_mk analyticAt_id hg he).self_of_nhds
  have h2 := hev.self_of_nhds
  simp only [id, Complex.ofReal_one] at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- `s ↦ s` with the value `1` at `0`. -/
def viso (s : ℝ) : ℂ := if s = 0 then 1 else s

/-- `viso` meets D-V's clause on punctured neighbourhoods (mutant V1's form). -/
theorem viso_punct : ∀ t (_ : t ∈ (Set.univ : Set ℝ)), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
    X (t : ℂ) = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, viso s = g s := by
  intro t _
  refine ⟨id, analyticAt_id, rfl, ?_⟩
  by_cases ht : t = 0
  · subst ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp [viso, hs']
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht)] with s hs
    simp [viso, hs]

/-- **D-V pins the value at the point.** `viso` does not represent `X` (mutant V1: the punctured
form accepts it, `viso_punct`). -/
theorem not_realRep_iso : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) viso := by
  intro h
  obtain ⟨g, hg, he, hev⟩ := h 0 trivial
  have h1 := (eq_nhds_of_mk analyticAt_id hg he).self_of_nhds
  have h2 := hev.self_of_nhds
  simp only [viso, ↓reduceIte, id, Complex.ofReal_zero] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2

/-! ## D-θ: sanity tests -/

theorem upper_mem (s : ℝ) : (s : ℂ) + Complex.I ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (.inr (by simp))

/-- **Honest.** `arg (s + i)` is a continuous argument of `s + i` on `ℝ`. -/
theorem contArg_upper : ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I)
    (fun s => Complex.arg ((s : ℂ) + Complex.I)) := by
  refine ⟨fun s _ => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Continuous (fun s : ℝ => (s : ℂ) + Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + Complex.I)
    (Complex.continuousAt_arg (upper_mem s)) hc.continuousAt).continuousWithinAt

/-- `arg (s + i)`, shifted by `2π` for `s > 0`: an argument at every point, not continuous. -/
def thetaJump (s : ℝ) : ℝ := Complex.arg ((s : ℂ) + Complex.I) + if 0 < s then 2 * Real.pi else 0

theorem thetaJump_pointwise (S : ℂ) (a : ℝ) (h : S = (‖S‖ : ℂ) * Complex.exp (a * Complex.I))
    (k : ℝ) (hk : k = 2 * Real.pi ∨ k = 0) :
    S = (‖S‖ : ℂ) * Complex.exp (((a + k : ℝ) : ℂ) * Complex.I) := by
  rcases hk with rfl | rfl
  · rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    push_cast
    rw [add_mul, Complex.exp_add, show (2 * (Real.pi : ℂ) * Complex.I) = 2 * Real.pi * Complex.I
      from rfl, Complex.exp_two_pi_mul_I, mul_one]
  · simpa using h

theorem thetaJump_not_continuous : ¬ ContinuousAt thetaJump 0 := by
  intro h
  have ha : ContinuousAt (fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)) 0 :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (upper_mem 0))
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  have := h.sub ha
  refine step_not_continuousAt (c := 2 * Real.pi) (by positivity) ?_
  refine this.congr (Eventually.of_forall fun s => ?_)
  simp [thetaJump]

/-- **D-θ asks for continuity** (mutant A1): `thetaJump` is an argument of `s + i` at every point
but not a continuous argument on `ℝ`. -/
theorem not_contArg_jump :
    (∀ t ∈ (Set.univ : Set ℝ), ((t : ℂ) + Complex.I) =
      (‖(t : ℂ) + Complex.I‖ : ℂ) * Complex.exp (thetaJump t * Complex.I)) ∧
    ¬ ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I) thetaJump := by
  refine ⟨fun t _ => ?_, fun h => thetaJump_not_continuous
    ((h.1 0 trivial).continuousAt Filter.univ_mem)⟩
  unfold thetaJump
  split_ifs
  · exact thetaJump_pointwise _ _ (Complex.norm_mul_exp_arg_mul_I _).symm _ (.inl rfl)
  · exact thetaJump_pointwise _ _ (Complex.norm_mul_exp_arg_mul_I _).symm _ (.inr rfl)

/-! ## The runs (kernel) -/

/-- The run's certificate on `x`: `v = x²/2`, no log term, no root sum. -/
def isX : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty
  | _ => false

theorem isX_ok : isX = true := by decide +kernel

theorem x_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr .x = .ran rc o h (.integral c hc) ∧
      c.v = Lvl.x o.n * Lvl.x o.n / 2 ∧ c.logs = [] ∧ c.roots = [] := by
  have := isX_ok
  unfold isX at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    exact ⟨rc, o, h, c, hc, heq, this.1.1, this.1.2, this.2⟩
  · simp at this

/-- The run's certificate on `e`: `v = 0`, the single log term `q·log x`, no root sum. -/
def isLogq (q : ℚ) (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
      decide (c.v = 0) && decide (c.logs = [(q, Lvl.x o.n)]) && c.roots.isEmpty
  | _ => false

/-- `1/(2x)`. -/
def inv2x : Expr := .inv (.mul (.rat 2) .x)

theorem inv2x_ok : isLogq (1/2) inv2x = true := by decide +kernel
theorem invx_ok : isLogq 1 (.inv .x) = true := by decide +kernel

theorem logq_run {q : ℚ} {e : Expr} (hok : isLogq q e = true) :
    ∃ (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
      (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
      integrateExpr e = .ran rc o h (.integral c hc) ∧
        c.v = 0 ∧ c.logs = [(q, Lvl.x o.n)] ∧ c.roots = [] := by
  unfold isLogq at hok
  split at hok
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    exact ⟨rc, o, h, c, hc, heq, hok.1.1, hok.1.2, hok.2⟩
  · simp at hok

theorem x_cond (s : ℝ) : ∀ cd ∈ Expr.x.conditions, cd.RealHoldsAt s := fun cd hcd => by
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd

theorem inv2x_cond {s : ℝ} (hs : s ≠ 0) : ∀ cd ∈ inv2x.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [inv2x, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, hs]

theorem invx_cond {s : ℝ} (hs : s ≠ 0) : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, hs]

/-! ## Path tests -/

/-- `X·X/2` is the germ of `z ↦ z·z/2`. -/
theorem half_sq_mk (s : ℝ) : ∃ hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ),
    X (s : ℂ) * X (s : ℂ) / 2 = mk (s : ℂ) (fun z : ℂ => z * z / 2) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ) :=
    (analyticAt_id.mul analyticAt_id).div_const
  refine ⟨hA, ?_⟩
  rw [div_eq_iff (two_ne_zero), ← map_ofNat (algebraMap ℂ (M (s : ℂ))) 2]
  show mk _ id _ * mk _ id _ = mk _ _ _ * mk _ (fun _ => (2 : ℂ)) (MeromorphicAt.const 2 _)
  rw [mk_mul, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp only [Pi.mul_apply, id]; ring

/-- **Path test (a `v`-only answer, the corpus's largest class).** `integrateExpr x` answers
`integral`; on `ℝ`, `s ↦ s²/2` represents `v` for every family of the run's maps, and the real form
is `t²/2`, with derivative `t` (A6b-R). -/
theorem path_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr .x = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧
      ∀ t : ℝ, realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ _ _ => 0) t = t * t / 2 ∧
        HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ _ _ => 0)) t t := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := x_run
  obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c hc hr Set.univ fun s _ => x_cond s
  have hV : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) := by
    intro t ht
    obtain ⟨hA, e⟩ := half_sq_mk t
    refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
    simp only [hv, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, hV, fun t => ⟨?_, ?_⟩⟩
  · simp only [realForm, hlogs, hroots, List.map_nil, List.sum_nil, add_zero]
    simp [Complex.mul_re]
  · have := realForm_hasDerivAt _ rc o h c hc hr Set.univ isOpen_univ (fun s _ => x_cond s) φ hφ
      htop (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) hV
      (by simp [hlogs]) (by simp [hroots]) (by simp [hlogs]) (by simp [hroots]) (by simp [hroots])
      t trivial
    simpa [realValAt] using this

/-- **Path test (a log term, on the negative axis).** `integrateExpr (1/(2x))` answers `integral`
with `(1/2)·log x`; on `(−∞, 0)`, where the complex principal logarithm of `x` is discontinuous
across the cut, the real form is `(1/2)·log|t|`, with derivative `1/(2t)` (A6b-R). -/
theorem path_inv2x_neg : ∃ (rc : RepCert) (o : RepOut) (h : repOf inv2x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr inv2x = .ran rc o h (.integral c hc) ∧ c.logs = [((1/2 : ℚ), Lvl.x o.n)] ∧
    ∃ φ : ∀ s : ℝ, s ∈ Set.Iio (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Iio (0 : ℝ)),
        IsRep inv2x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      RealRep (Set.Iio 0) (fun s hs => φ s hs c.v) (fun _ => 0) ∧
      (∀ cu ∈ c.logs, RealRep (Set.Iio 0) (fun s hs => φ s hs cu.2) (fun s => (s : ℂ))) ∧
      ∀ t < 0, realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0) (fun _ _ _ => 0) t =
          Real.log |t| / 2 ∧
        HasDerivAt (realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0)
          (fun _ _ _ => 0)) (1 / (2 * t)) t := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := logq_run inv2x_ok
  have hcJ : ∀ s ∈ Set.Iio (0 : ℝ), ∀ cd ∈ inv2x.conditions, cd.RealHoldsAt s :=
    fun s hs => inv2x_cond (ne_of_lt hs)
  obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c hc hr _ hcJ
  have hV : RealRep (Set.Iio 0) (fun s hs => φ s hs c.v) (fun _ => 0) := by
    rw [hv]; exact rr_zero φ
  have hU : ∀ cu ∈ c.logs, RealRep (Set.Iio 0) (fun s hs => φ s hs cu.2) (fun s => (s : ℂ)) := by
    intro cu hcu; rw [hlogs, List.mem_singleton] at hcu; subst hcu; exact rr_x φ hφ
  refine ⟨rc, o, h, c, hc, hr, hlogs, φ, hφ, hV, hU, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [realForm, hlogs, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Complex.zero_re, zero_add, Complex.norm_real, Real.norm_eq_abs]
    push_cast; ring
  · have := realForm_hasDerivAt _ rc o h c hc hr (Set.Iio 0) isOpen_Iio hcJ φ hφ htop
      (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0) (fun _ _ _ => 0) hV hU (by simp [hroots])
      (fun cu hcu s hs => by simpa using ne_of_lt hs) (by simp [hroots]) (by simp [hroots]) t ht
    convert this using 1
    simp [realValAt, inv2x]

/-- **Path test (A6b-NV).** For `1/x` at `r = 1`: within `(1, 2)` there is an interval on which every
hypothesis of A6b-R holds, and the real form is an antiderivative of `1/t` at its points. -/
theorem path_invx_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (t : ℝ) (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ), 1 < t ∧ t < 2 ∧
      HasDerivAt (realForm c V U S θ) t⁻¹ t := by
  obtain ⟨rc, o, h, c, hc, hr, -⟩ := logq_run invx_ok
  obtain ⟨a, b, h1, h2, h3, -, -, -, -, V, U, S, θ, -, -, -, -, -, -, hd⟩ :=
    realForm_nonvacuous _ rc o h c hc hr (r := 1) (invx_cond one_ne_zero) one_pos
  refine ⟨rc, o, h, c, hc, hr, (a + b) / 2, V, U, S, θ, by linarith, by linarith, ?_⟩
  have := hd ((a + b) / 2) ⟨by linarith, by linarith⟩
  simpa [realValAt] using this

/-! ## Negative controls -/

/-- **Negative control (D-V's full neighbourhood).** On `1/x`'s run and `J = (0, ∞)`, the function
`viso' = s` except `viso' 1 = 2` meets D-V's clause on punctured neighbourhoods at every point of `J`
(mutant V1's form), and the real form `log‖viso'‖` built from it is not differentiable at `1`. -/
def viso' (s : ℝ) : ℂ := if s = 1 then 2 else s

theorem punct_rep_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),
        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ cu ∈ c.logs, ∀ t (ht : t ∈ Set.Ioi (0 : ℝ)), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
        φ t ht cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, viso' s = g s) ∧
      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ => viso') (fun _ _ _ => 0) (fun _ _ _ => 0))
        (realValAt 1 (.inv .x)) 1 := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := logq_run invx_ok
  obtain ⟨φ, hφ, -⟩ := run_family _ rc o h c hc hr (Set.Ioi 0) fun s hs => invx_cond (ne_of_gt hs)
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, fun cu hcu t ht => ?_, fun hd => ?_⟩
  · rw [hlogs, List.mem_singleton] at hcu; subst hcu
    refine ⟨id, analyticAt_id, (hφ t ht).2.1, ?_⟩
    by_cases h1 : t = 1
    · subst h1
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 1 := hs
      simp [viso', hs']
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with s hs
      simp [viso', hs]
  · have hF : realForm c (fun _ => 0) (fun _ => viso') (fun _ _ _ => 0) (fun _ _ _ => 0) =
        fun s => Real.log ‖viso' s‖ := by
      funext s; simp [realForm, hlogs, hroots]
    rw [hF] at hd
    refine not_continuousAt_of_punct (G := fun s : ℝ => Real.log |s|) ?_ ?_ ?_ hd.continuousAt
    · exact (Real.continuousAt_log (by norm_num)).comp continuous_abs.continuousAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 1 := hs
      simp [viso', hs']
    · simp [viso']
      norm_num [Real.log_ne_zero]

/-- The control certificate on `x`'s run: `x²/2 + log x − log 2x` (checked: the pair cancels). -/
def ctlExcl : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral _ _) =>
      checkTowerIntegral o.T o.top
        ⟨Lvl.x o.n * Lvl.x o.n / 2, [((1 : ℚ), Lvl.x o.n), ((-1 : ℚ), 2 * Lvl.x o.n)], []⟩ &&
      decide (2 * Lvl.x o.n ≠ Lvl.x o.n)
  | _ => false

theorem ctlExcl_ok : ctlExcl = true := by decide +kernel

/-- The control's real form: `s²/2 + log|s| − log|2s|`. -/
def ctlU {n : ℕ} (a : Lvl n) (s : ℝ) : ℂ := if a = Lvl.x n then (s : ℂ) else 2 * s

/-- **Negative control (an excluded point inside `J`).** On `x`'s run, a **checked** certificate
(the run's tower; `x²/2 + log x − log 2x`), `J = ℝ` (no condition fails), a family of the run's
maps and representatives meeting every hypothesis of A6b-S **except** that the log arguments'
values vanish at `0`: the real form is not differentiable at `0` (its value there is `0`, its
limit `−log 2`). Crossing such points is A6d's (decision 4). -/
theorem excluded_point_fails : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = Expr.x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧
      (∀ cu ∈ c.logs, RealRep Set.univ (fun s hs => φ s hs cu.2) (ctlU cu.2)) ∧
      c.roots = [] ∧ (∃ cu ∈ c.logs, ctlU cu.2 0 = 0) ∧
      ¬ HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) ctlU (fun _ _ _ => 0) (fun _ _ _ => 0))
        (realValAt 0 .x) 0 := by
  have hok := ctlExcl_ok
  unfold ctlExcl at hok
  split at hok
  · rename_i rc o h c0 hc0 hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc, hne⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr Set.univ fun s _ => x_cond s
    have hV : RealRep Set.univ (fun s hs => φ s hs (Lvl.x o.n * Lvl.x o.n / 2))
        (fun s => (s : ℂ) * s / 2) := by
      intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    refine ⟨rc, o, h, _, hc, φ, hφ, htop, hV, fun cu hcu t ht => ?_, rfl,
      ⟨_, List.mem_cons_self, by simp [ctlU]⟩, fun hd => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl
      · refine ⟨id, analyticAt_id, (hφ t ht).2.1, Eventually.of_forall fun s => ?_⟩
        simp [ctlU]
      · refine ⟨fun z => 2 * z, analyticAt_const.mul analyticAt_id, ?_,
          Eventually.of_forall fun s => by simp [ctlU, hne]⟩
        show φ t ht (2 * Lvl.x o.n) = _
        rw [map_mul, map_ofNat, (hφ t ht).2.1, ← map_ofNat (algebraMap ℂ (M (t : ℂ))) 2]
        exact mk_mul (t : ℂ) (MeromorphicAt.const 2 _) (MeromorphicAt.id _)
    · let G : ℝ → ℝ := fun s => s * s / 2 - Real.log 2
      refine not_continuousAt_of_punct (G := G) (by fun_prop) ?_ ?_ hd.continuousAt
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := hs
        simp only [realForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ctlU, ↓reduceIte, hne, G]
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
          Real.log_mul (by norm_num) (abs_ne_zero.2 hs')]
        simp [Complex.mul_re]
        ring
      · simp only [realForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ctlU, ↓reduceIte, hne, G]
        simp
        norm_num
  · simp at hok

/-- **Mutant S1, proved false.** A6b-S without the hypothesis that the log arguments' values are
nonzero on `J`. -/
def StructNoU0 : Prop :=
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
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t

theorem structNoU0_false : ¬ StructNoU0 := by
  intro H
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hV, hU, hroots, -, hd⟩ := excluded_point_fails
  exact hd (H .x o c hc Set.univ isOpen_univ (fun s _ => x_cond s) φ hφ htop _ ctlU
    (fun _ _ _ => 0) (fun _ _ _ => 0) hV hU (by simp [hroots]) (by simp [hroots])
    (by simp [hroots]) 0 trivial)

/-! ## Negative control: representatives need coherence -/

/-- At each `s`, the constant germ with value `s`: analytic at every point, not coherent. -/
def pconst (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) s

/-- **Negative control (A6b-E needs A6a's coherence).** `pconst` is a family of analytic germs with
no representative: near each `t` one would have `V = t`. -/
theorem no_rep_pconst : ¬ ∃ V, RealRep Set.univ pconst V := by
  rintro ⟨V, hV⟩
  have hloc : ∀ t : ℝ, ∀ᶠ s in 𝓝 t, V s = t := fun t => by
    obtain ⟨g, hg, he, hev⟩ := hV t trivial
    have he' : mk (t : ℂ) (fun _ => (t : ℂ)) (analyticAt_const (v := (t : ℂ))).meromorphicAt =
        mk (t : ℂ) g hg.meromorphicAt := he
    filter_upwards [hev, ev_real (eq_nhds_of_mk analyticAt_const hg he')] with s hs h2
    rw [hs, ← h2]
  obtain ⟨s, hs, hs0⟩ := ((hloc 0).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {s : ℝ | s ≠ 0} ∈ 𝓝[≠] (0 : ℝ)) |>.exists
  have h1 := (hloc s).self_of_nhds
  rw [hs] at h1
  exact hs0 (by exact_mod_cast h1.symm)

/-- **Mutant E1, proved false.** A6b-E's gluing lemma without coherence. -/
theorem realRepNoCoh_false : ¬ (∀ (J : Set ℝ), IsOpen J → ∀ p : ∀ s : ℝ, s ∈ J → M (s : ℂ),
    (∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) → ∃ V, RealRep J p V) := fun H =>
  no_rep_pconst (H Set.univ isOpen_univ pconst fun s _ => ⟨fun _ => s, analyticAt_const, rfl⟩)

end Risch.Analytic.TestsA6b

#print axioms Risch.Analytic.TestsA6b.not_realRep_zero
#print axioms Risch.Analytic.TestsA6b.not_realRep_iso
#print axioms Risch.Analytic.TestsA6b.contArg_upper
#print axioms Risch.Analytic.TestsA6b.not_contArg_jump
#print axioms Risch.Analytic.TestsA6b.path_x
#print axioms Risch.Analytic.TestsA6b.path_inv2x_neg
#print axioms Risch.Analytic.TestsA6b.path_invx_nv
#print axioms Risch.Analytic.TestsA6b.punct_rep_fails
#print axioms Risch.Analytic.TestsA6b.excluded_point_fails
#print axioms Risch.Analytic.TestsA6b.structNoU0_false
#print axioms Risch.Analytic.TestsA6b.no_rep_pconst
#print axioms Risch.Analytic.TestsA6b.realRepNoCoh_false
