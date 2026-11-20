import Risch.Analytic.Branch

/-!
# ADR 0042 (the analytic model, stage A5a): the pointwise meaning of `integrateExpr`'s `integral` answers

Signed off by the lead (2026-11-19) as draft v2 (`notes/decisions/0042-analytic-a5a.md`); this
file is that draft, ported unchanged (stage A5a-b).

* **D-E** `toK : Expr → ExprK ℚ(i)` (ADR 0041's decision 6): the embedding, `rat q ↦ cst q`.
  `toK_eval`, `toK_defined`: it preserves values and definedness in every structure, for every
  ring hom `σ` of the constants.
* **D-B1** `LogBranches z₀ φ c ℓ`: for each log term `(cᵢ, uᵢ)` of the certificate `c`, the chosen
  germ `ℓ uᵢ` is analytic at `z₀` and `exp (ℓ uᵢ) = φ uᵢ` (a **local logarithm** of `φ uᵢ`; keyed
  by the argument `uᵢ`, not by its position). **D-B2** `RootBranches z₀ φ c ρ`: the same for every
  root-sum term `S_rs(α)` (`α` a root of `R_rs` in `ℂ`), keyed by `(rs, α)`.
* **D-A** `antiGerm z₀ φ c ℓ ρ = φ v + Σ cᵢ·ℓ uᵢ + Σ_rs Σ_α α·ρ rs α`: the certificate's
  antiderivative, read through `φ` with the chosen branches.
* **A5a-S** `integral_germ_struct`: if `integrateExpr e` answers `integral` with certificate `c`,
  then in **every** exp/log structure `S` on the germ field at **any** `z₀ ∈ ℂ`, for every map `φ`
  of the run's tower representing `e` there (`IsRep`; it exists when `e` is defined: `repOf_sound`)
  and every choice of branches `ℓ`, `ρ`, `(antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀)`.
* **A5a** `integral_germ` (the headline, the brief's shape): with the integrand read by `kbridge`
  (branches `L` per `log` argument and a domain `D` containing them; ADR 0041),
  `(antiGerm …)′` is the germ of `cvalL L (toK e)`. **Two independent layers of branch choice:**
  `L` (the integrand) and `ℓ`, `ρ` (the antiderivative).
* **A5a-X** `branch_exists_iff` (**the excluded points**): a germ `p` has a local logarithm iff it
  is the germ of a function analytic and nonzero at `z₀`. So **the antiderivative's branch layer**
  is silent exactly where some `φ uᵢ` or `S_rs(α)` has a zero or a pole at `z₀` (A6 crosses those
  points). A5a's full silent set is the union with **the integrand's layer** (`kbridge`'s
  hypotheses on `(L, D)`, `IsRep` in `D`'s structure); since `IsRep` pins `φ` in `D.toExpLog`, the
  branch layer's excluded set depends on `(L, D)` (review L-3).
* **A5a-NV** `real_principal_hyps`: at a real `r` where ADR 0026's conditions hold
  (`RealLocal`), the principal branches and ADR 0041's `cSDom r` satisfy `kbridge`'s hypotheses
  for `toK e` (as ADR 0040's `cbridge`); with `repOf_sound` and `branch_exists_iff`, A5a's
  hypotheses are met (`integral_germ_real`), **for answers with a real point where ADR 0026's
  conditions hold** (review M-1).
* **v2 (the review of `d63888ce`).** `rep_exists_of_kbridge` (L-6: the run's map exists for every
  `(L, D)` meeting `kbridge`'s hypotheses). `logArg_ne_zero`, `rootArg_ne_zero` (L-3(c): no log
  argument and no root-sum term is `0`, by the checker's `uᵢ ≠ 0` and `rootOkG`).
  `negq_nonvacuous`, `negq_integral_nonvacuous` (M-1(b): `log(−(x² + 1))`, an `integral` answer
  with no real point where ADR 0026's conditions hold, at the non-real point `2i` with
  `ExpDomain.ofClosure`). The general case is A4-NG's (ADR 0041).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch Risch.Build Risch.Interval Risch.M2I Risch.Trig

/-! ## D-E: the embedding `Expr → ExprK ℚ(i)` -/

/-- **D-E.** `Expr` as `ExprK ℚ(i)`: the same tree, `rat q ↦ cst q`. -/
def toK : Expr → ExprK QI
  | .x => .x
  | .rat q => .cst (q : QI)
  | .add a b => .add (toK a) (toK b)
  | .mul a b => .mul (toK a) (toK b)
  | .neg a => .neg (toK a)
  | .inv a => .inv (toK a)
  | .zpow a k => .zpow (toK a) k
  | .exp a => .exp (toK a)
  | .log a => .log (toK a)

section Embed

variable {L : Type} [Field L] [Differential L]

/-- **D-E, values.** For every ring hom `σ` of the constants. -/
theorem toK_eval (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).eval σ S X = e.eval S X := by
  induction e with
  | x => rfl
  | rat q => show σ ((q : ℚ) : QI) = (q : L); exact map_ratCast σ q
  | add a b iha ihb => simp only [toK, ExprK.eval, Expr.eval, iha, ihb]
  | mul a b iha ihb => simp only [toK, ExprK.eval, Expr.eval, iha, ihb]
  | neg a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | inv a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | zpow a k iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | exp a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | log a iha => simp only [toK, ExprK.eval, Expr.eval, iha]

/-- **D-E, definedness.** -/
theorem toK_defined (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).Defined σ S X ↔ e.Defined S X := by
  induction e with
  | x => exact Iff.rfl
  | rat q => exact Iff.rfl
  | add a b iha ihb => simp only [toK, ExprK.Defined, Expr.Defined, iha, ihb]
  | mul a b iha ihb => simp only [toK, ExprK.Defined, Expr.Defined, iha, ihb]
  | neg a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha]
  | inv a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | zpow a k iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | exp a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | log a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]

end Embed

/-! ## D-B, D-A: branches and the antiderivative germ -/

section Anti

variable (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n}

/-- The roots of a root sum's `R` in `ℂ` (distinct), as `checkTowerIntegral_sound_gen` sums them. -/
def rootsC (rs : RootSumX n) : Finset ℂ :=
  open Classical in ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ)).roots.toFinset

/-- `S_rs(α)` read through `φ`. -/
def rootArg (φ : Lvl n →+* M z₀) (rs : RootSumX n) (α : ℂ) : M z₀ :=
  ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α)

/-- **D-B1.** Chosen local logarithms of the certificate's log arguments, keyed by argument. -/
def LogBranches (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀) : Prop :=
  ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2

/-- **D-B2.** Chosen local logarithms of the root-sum terms `S_rs(α)`, keyed by `(rs, α)`. -/
def RootBranches (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ρ : RootSumX n → ℂ → M z₀) :
    Prop :=
  ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArg z₀ φ rs α

/-- **D-A.** The certificate's antiderivative `v + Σ cᵢ·log uᵢ + Σ_rs Σ_α α·log S_rs(α)`, read
through `φ` with the chosen branches. -/
def antiGerm (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) : M z₀ :=
  φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- The logarithmic derivative of `exp a` is `a′` (for analytic `a`). -/
theorem logDeriv_expAn {a : M z₀} (ha : a ∈ AnG z₀) :
    Differential.logDeriv (expAn z₀ a) = a′ := by
  obtain ⟨g, hg, rfl⟩ := ha
  have hne := expAn_ne_zero (z₀ := z₀) (a := mk z₀ g hg.meromorphicAt) ⟨g, hg, rfl⟩
  have hd : (expAn z₀ (mk z₀ g hg.meromorphicAt))′ =
      (mk z₀ g hg.meromorphicAt)′ * expAn z₀ (mk z₀ g hg.meromorphicAt) := by
    rw [expAn_mk hg, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hg.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]
  rw [Differential.logDeriv, hd, mul_div_assoc, div_self hne, mul_one]

theorem ratCast_deriv (q : ℚ) : ((q : M z₀))′ = 0 := by
  rw [← map_ratCast (algebraMap ℂ (M z₀)) q]; exact const_deriv z₀ _

/-- **The derivative of the antiderivative germ**, for any `φ` commuting with the derivations. -/
theorem antiGerm_deriv (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    (antiGerm z₀ φ c ℓ ρ)′ = (φ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArg z₀ φ rs α)).sum := by
  rw [antiGerm, map_add, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu hcu => ?_
    obtain ⟨hA, hE⟩ := hℓ cu hcu
    simp only [Function.comp_apply, Derivation.leibniz, ratCast_deriv, smul_eq_mul, mul_zero,
      add_zero]
    rw [← hE, logDeriv_expAn z₀ hA, mul_comm]
  · refine List.map_congr_left fun rs hrs => ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hA, hE⟩ := hρ rs hrs α hα
    rw [Derivation.leibniz, const_deriv, smul_zero, add_zero, smul_eq_mul, ← hE,
      logDeriv_expAn z₀ hA, mul_comm]

end Anti

/-! ## A5a-S and A5a: the headlines -/

/-- **A5a-S (structure form).** For any certificate `c` that `checkTowerIntegral` accepts on the
run's tower and top value (in particular the one of an `integral` answer of `integrateExpr e`), in
every exp/log structure `S` on the germ field at any `z₀ ∈ ℂ`, for every map `φ` of the run's
tower that represents `e` there, and every choice of local logarithms `ℓ` (of the log arguments)
and `ρ` (of the root-sum terms), the antiderivative germ has derivative `e`'s value. -/
theorem integral_germ_struct (e : Expr) (o : RepOut)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (z₀ : ℂ) (S : ExpLog (M z₀))
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals S (X z₀) φ)
    (htop : φ o.top = e.eval S (X z₀)) (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    (antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀) := by
  classical
  rw [antiGerm_deriv z₀ φ c ℓ ρ hℓ hρ, ← htop]
  have := checkTowerIntegral_sound_gen o.T c hc φ hφ.1 (C := ℂ) (const_deriv z₀)
  rw [this]
  rfl

/-- **A5a (the headline).** If `integrateExpr e` answers `integral` with certificate `c`, then at
any `z₀ ∈ ℂ`, for every choice `L` of local branches of `e`'s logarithms (per `log` argument) for
which a domain `D` exists (`kbridge`'s hypotheses on `toK e`), for every map `φ` of the run's
tower representing `e` in `D`'s structure, and every choice of local logarithms `ℓ`, `ρ` for the
antiderivative, the antiderivative germ has derivative the germ of `cvalL L (toK e)`, the
integrand's reading with the branches `L`. -/
theorem integral_germ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A)
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ)
    (htop : φ o.top = e.eval D.toExpLog (X z₀)) (ℓ : Lvl o.n → M z₀)
    (ρ : RootSumX o.n → ℂ → M z₀) (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      (antiGerm z₀ φ c ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  -- `hr` ties `c` to the run's answer (rule 9c); the proof needs only `hc` (A5a-S).
  have _ := hr
  obtain ⟨-, hF, hev⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  refine ⟨hF, ?_⟩
  rw [integral_germ_struct e o c hc z₀ D.toExpLog φ hφ htop ℓ ρ hℓ hρ,
    ← toK_eval (σZ z₀), hev]

/-- **The run's map exists** where `e` is defined (`repOf_sound`, `X′ = 1`). -/
theorem rep_exists (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ φ : Lvl o.n →+* M z₀, IsRep e.subterms o.T o.vals S (X z₀) φ ∧ φ o.top = e.eval S (X z₀) :=
  (repOf_sound e rc o h).2.2 S (X z₀) (X_deriv z₀) hdef

/-! ## A5a-X: the excluded points -/

/-- **A5a-X.** A germ has a local logarithm (an analytic germ `a` with `exp a = p`) iff it is the
germ of a function analytic and nonzero at `z₀`. So `LogBranches`/`RootBranches` can be met iff no
`φ uᵢ` and no `S_rs(α)` has a zero or a pole at `z₀`: **the antiderivative's branch layer** is
silent exactly at those points. A5a is also silent where the integrand's layer fails (`kbridge`'s
hypotheses on `(L, D)`, `IsRep`), and the branch layer's excluded set depends on `(L, D)`, through
`φ` (review L-3). -/
theorem branch_exists_iff (z₀ : ℂ) (p : M z₀) :
    (∃ a ∈ AnG z₀, expAn z₀ a = p) ↔
      ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g z₀, g z₀ ≠ 0 ∧ p = mk z₀ g hg.meromorphicAt := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, hf.cexp, Complex.exp_ne_zero _, expAn_mk hf⟩
  · rintro ⟨g, hg, h0, rfl⟩
    have h1 : g z₀ / g z₀ ∈ Complex.slitPlane := by
      rw [div_self h0]; exact Complex.one_mem_slitPlane
    have hq : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg.div_const
    have hℓ : AnalyticAt ℂ (fun z => Complex.log (g z / g z₀) + Complex.log (g z₀)) z₀ :=
      (hq.clog h1).add analyticAt_const
    refine ⟨mk z₀ _ hℓ.meromorphicAt, ⟨_, hℓ, rfl⟩, ?_⟩
    rw [expAn_mk hℓ, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ≠ 0 :=
      hq.continuousAt.eventually_ne (by rw [div_self h0]; exact one_ne_zero)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp only [Function.comp_apply, Complex.exp_add, Complex.exp_log hz, Complex.exp_log h0]
    field_simp

/-! ## A5a-NV: principal branches in `cSDom r` at real points (ADR 0026's conditions) -/

/-- The principal branches: `log a ↦ Complex.log ∘ cval a`. -/
def Lprin : ExprK QI → ℂ → ℂ := fun a z => Complex.log (cval a z)

theorem cvalL_Lprin (e : ExprK QI) : cvalL Lprin e = cval e := by
  induction e with
  | x => rfl
  | cst c => rfl
  | add a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | mul a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | neg a ih => funext z; simp [cvalL, cval, ih]
  | inv a ih => funext z; simp [cvalL, cval, ih]
  | zpow a k ih => funext z; simp [cvalL, cval, ih]
  | exp a ih => funext z; simp [cvalL, cval, ih]
  | log a _ => funext z; simp [cvalL, cval, Lprin]

theorem toK_allSub (e : Expr) : (toK e).allSub = e.allSub.map toK := by
  induction e with
  | x => rfl
  | rat q => rfl
  | add a b iha ihb => simp [toK, ExprK.allSub, Expr.allSub, iha, ihb]
  | mul a b iha ihb => simp [toK, ExprK.allSub, Expr.allSub, iha, ihb]
  | neg a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | inv a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | zpow a k ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | exp a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | log a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]

theorem mem_toK_subterms {s : ExprK QI} {e : Expr} :
    s ∈ (toK e).subterms ↔ ∃ s' ∈ e.subterms, toK s' = s := by
  rw [ExprK.mem_subterms, toK_allSub, List.mem_map]
  simp only [Expr.mem_subterms]

/-- At a real `r` where ADR 0026's conditions of every subterm hold, `cval (toK s)` is analytic at
`r` and agrees with the real reading on `ℝ` near `r` (the induction of ADR 0040's `cbridge`). -/
theorem cval_toK_real (r : ℝ) (s : Expr) (h : ∀ t ∈ s.subterms, RealLocal r t) :
    AnalyticAt ℂ (cval (toK s)) r ∧ ∀ᶠ t : ℝ in 𝓝 r, cval (toK s) t = (realValAt t s : ℂ) := by
  induction s with
  | x => exact ⟨analyticAt_id, Eventually.of_forall fun t => rfl⟩
  | rat q =>
    refine ⟨analyticAt_const, Eventually.of_forall fun t => ?_⟩
    show σC ((q : ℚ) : QI) = _
    simp [realValAt, map_ratCast]
  | add a b iha ihb =>
    obtain ⟨ha, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨hb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    refine ⟨ha.add hb, ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [toK, cval, realValAt, h1, h2]
  | mul a b iha ihb =>
    obtain ⟨ha, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨hb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    refine ⟨ha.mul hb, ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [toK, cval, realValAt, h1, h2]
  | neg a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    refine ⟨ha.neg, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | inv a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    have hF0 : cval (toK a) r ≠ 0 := by rw [ra.self_of_nhds]; exact_mod_cast h0
    refine ⟨ha.inv hF0, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | zpow a k iha =>
    obtain ⟨ha, ra⟩ := iha fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    have hk : 0 ≤ k ∨ cval (toK a) r ≠ 0 := by
      by_cases hk : k < 0
      · right; rw [ra.self_of_nhds]; exact_mod_cast h0 hk
      · left; omega
    refine ⟨(mk_zpow ha k hk).1, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | exp a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    refine ⟨ha.cexp, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1, Complex.ofReal_exp]
  | log a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    have hFr : cval (toK a) r = (realValAt r a : ℂ) := ra.self_of_nhds
    have hslit : cval (toK a) r ∈ Complex.slitPlane := by
      rw [hFr]; exact Complex.ofReal_mem_slitPlane.2 hpos
    refine ⟨ha.clog hslit, ?_⟩
    have hposn : ∀ᶠ t : ℝ in 𝓝 r, 0 < realValAt t a := by
      have hc : ContinuousAt (fun t : ℝ => (cval (toK a) t).re) r :=
        Complex.continuous_re.continuousAt.comp
          (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)
      have : ∀ᶠ t : ℝ in 𝓝 r, 0 < (cval (toK a) t).re :=
        hc.eventually (lt_mem_nhds (by show 0 < (cval (toK a) r).re; rw [hFr]; simpa using hpos))
      filter_upwards [this, ra] with t h1 h2
      rw [h2] at h1; simpa using h1
    filter_upwards [ra, hposn] with t h1 h2
    show Complex.log (cval (toK a) t) = _
    rw [h1, realValAt, Complex.ofReal_log h2.le]

/-- Subterms of a subterm are subterms (for `RealLocal`). -/
theorem realLocal_sub {r : ℝ} {e s : Expr} (h : ∀ t ∈ e.subterms, RealLocal r t)
    (hs : s ∈ e.subterms) : ∀ t ∈ s.subterms, RealLocal r t := fun t ht =>
  h t (Expr.mem_subterms.2 (Expr.allSub_trans (Expr.mem_subterms.1 ht) (Expr.mem_subterms.1 hs)))

/-- **A5a-NV.** At a real `r` where ADR 0026's conditions of every subterm of `e` hold, the
principal branches and ADR 0041's `cSDom r` (ADR 0040's `cS r` as a domain) satisfy `kbridge`'s
hypotheses for `toK e`: a branch choice with a domain exists. -/
theorem real_principal_hyps (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    (∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (Lprin a) r ∧ ∀ᶠ z in 𝓝 (r : ℂ), Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL Lprin a r ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) r,
      mk (r : ℂ) (cvalL Lprin a) h.meromorphicAt ∈ (cSDom r).A) ∧
    (∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (Lprin a) r,
      mk (r : ℂ) (Lprin a) h.meromorphicAt ∈ (cSDom r).A) := by
  -- a log node of `toK e` is `toK` of a log node of `e`, whose argument is real and positive
  have hlog : ∀ a, ExprK.log a ∈ (toK e).subterms → ∃ a' : Expr, a = toK a' ∧
      AnalyticAt ℂ (cval (toK a')) r ∧ (∀ᶠ t : ℝ in 𝓝 r, cval (toK a') t = (realValAt t a' : ℂ)) ∧
      0 < realValAt r a' ∧ AnalyticAt ℂ (Lprin (toK a')) r ∧
      ∀ᶠ t : ℝ in 𝓝 r, Lprin (toK a') t = (realValAt t (.log a') : ℂ) := by
    intro a ha
    obtain ⟨s', hs', hs'e⟩ := mem_toK_subterms.1 ha
    cases s' <;> simp only [toK, reduceCtorEq] at hs'e
    rename_i a'
    obtain rfl := (ExprK.log.inj hs'e)
    have hl := cval_toK_real r (.log a') (realLocal_sub h hs')
    have ha' := cval_toK_real r a' fun t ht => realLocal_sub h hs' t
      ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr ht))
    have hpos : 0 < realValAt r a' := h _ hs' _ rfl
    exact ⟨a', rfl, ha'.1, ha'.2, hpos, hl.1, hl.2⟩
  -- every subterm's argument is real near `r`
  have hsub : ∀ s' ∈ e.subterms, AnalyticAt ℂ (cval (toK s')) r ∧
      ∀ᶠ t : ℝ in 𝓝 r, cval (toK s') t = (realValAt t s' : ℂ) :=
    fun s' hs' => cval_toK_real r s' (realLocal_sub h hs')
  have hchild : ∀ s' ∈ e.subterms, ∀ c ∈ s'.children, c ∈ e.subterms := fun s' hs' c hc =>
    Expr.mem_subterms.2 (Expr.allSub_trans (Expr.child_mem_allSub hc) (Expr.mem_subterms.1 hs'))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', rfl, han, ra', hpos, hL, -⟩ := hlog a ha
    refine ⟨hL, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (r : ℂ), cval (toK a') z ≠ 0 :=
      han.continuousAt.eventually_ne (by rw [ra'.self_of_nhds]; exact_mod_cast hpos.ne')
    filter_upwards [hne] with z hz
    rw [cvalL_Lprin, Lprin, Complex.exp_log hz]
  · intro a ha
    simp only [ExprK.conditions, List.mem_filterMap] at ha
    obtain ⟨s, hs, hsx⟩ := ha
    obtain ⟨s', hs', rfl⟩ := mem_toK_subterms.1 hs
    rw [cvalL_Lprin]
    cases s' with
    | inv a' =>
      simp only [toK, Option.some.injEq, ExprK.Cond.nonzero.injEq] at hsx
      subst hsx
      have h0 : realValAt r a' ≠ 0 := h _ hs' _ rfl
      have ra' := (hsub a' (hchild _ hs' a' (by simp [Expr.children]))).2
      rw [ra'.self_of_nhds]; exact_mod_cast h0
    | zpow a' k =>
      simp only [toK] at hsx
      split_ifs at hsx with hk
      simp only [Option.some.injEq, ExprK.Cond.nonzero.injEq] at hsx
      subst hsx
      have h0 : realValAt r a' ≠ 0 := h _ hs' (.nonzero a') (by simp [Expr.condOf, hk])
      have ra' := (hsub a' (hchild _ hs' a' (by simp [Expr.children]))).2
      rw [ra'.self_of_nhds]; exact_mod_cast h0
    | _ => simp [toK] at hsx
  · intro a ha hA
    obtain ⟨s', hs', hs'e⟩ := mem_toK_subterms.1 ha
    cases s' <;> simp only [toK, reduceCtorEq] at hs'e
    rename_i a'
    obtain rfl := ExprK.exp.inj hs'e
    obtain ⟨-, ra'⟩ := hsub a' (hchild _ hs' a' (by simp [Expr.children]))
    have he : cvalL Lprin (toK a') = cval (toK a') := cvalL_Lprin _
    revert hA; rw [he]; intro hA
    exact real_mem_of_eq hA ra'
  · intro a ha hA
    obtain ⟨a', rfl, -, -, -, hL, hLr⟩ := hlog a ha
    exact real_mem_of_eq hA hLr

/-- **A5a-R (the real-point corollary, with non-vacuity).** If `integrateExpr e` answers
`integral`, then at every real `r` where ADR 0026's real readings of `e`'s conditions hold: `e` is
defined in `cSDom r`'s structure, the run's map `φ` exists there, and for every such `φ` and every
choice of local logarithms `ℓ`, `ρ`, the antiderivative germ has derivative the germ of
`cval (toK e)`, an analytic continuation of the real integrand `t ↦ realValAt t e` near `r`. -/
theorem integral_germ_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    e.Defined (cSDom r).toExpLog (X (r : ℂ)) ∧
    (∃ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ ∧
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ))) ∧
    ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ)) →
      ∀ (ℓ : Lvl o.n → M (r : ℂ)) (ρ : RootSumX o.n → ℂ → M (r : ℂ)),
        LogBranches (r : ℂ) φ c ℓ → RootBranches (r : ℂ) φ c ρ →
        ∃ hF : AnalyticAt ℂ (cval (toK e)) r,
          (antiGerm (r : ℂ) φ c ℓ ρ)′ = mk (r : ℂ) (cval (toK e)) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 r, cval (toK e) t = (realValAt t e : ℂ) := by
  have hloc := realLocal_of_conditions r hcond
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps r e hloc
  obtain ⟨hdefK, -, -⟩ := kbridge (r : ℂ) Lprin (cSDom r) (toK e) hL hnz hexp hlogA
  have hdef : e.Defined (cSDom r).toExpLog (X (r : ℂ)) := (toK_defined (σZ r) _ _ e).1 hdefK
  refine ⟨hdef, rep_exists e rc o h r _ hdef, fun φ hφ htop ℓ ρ hℓ hρ => ?_⟩
  obtain ⟨hF, hg⟩ := integral_germ e rc o h c hc hr r Lprin (cSDom r) hL hnz hexp hlogA φ hφ htop
    ℓ ρ hℓ hρ
  have he : cvalL Lprin (toK e) = cval (toK e) := cvalL_Lprin _
  revert hF hg; rw [he]; intro hF hg
  exact ⟨hF, hg, (cval_toK_real r e hloc).2⟩

/-! ## v2 (the review of `d63888ce`): L-6, L-3(c), M-1(b) -/

/-- **L-6. The run's map exists for every `(L, D)` meeting `kbridge`'s hypotheses** (`kbridge`,
`toK_defined`, `rep_exists`): A5a's `φ` hypothesis is satisfiable wherever its `(L, D)` ones are. -/
theorem rep_exists_of_kbridge (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ φ : Lvl o.n →+* M z₀,
      IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ ∧ φ o.top = e.eval D.toExpLog (X z₀) := by
  obtain ⟨hdefK, -, -⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  have hdef := (toK_defined (σZ z₀) _ _ e).1 hdefK
  exact ⟨hdef, rep_exists e rc o h z₀ _ hdef⟩

/-! ### L-3(c): no degenerate log argument or root-sum term (the checker's `uᵢ ≠ 0`, `rootOkG`) -/

/-- A checked certificate's log arguments are nonzero, so `φ uᵢ ≠ 0` for every ring hom `φ` out of
the tower's field: `LogBranches` never asks for a logarithm of `0`. -/
theorem logArg_ne_zero {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {L : Type*} [Field L]
    (φ : Lvl n →+* L) : ∀ cu ∈ c.logs, φ cu.2 ≠ 0 := by
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro cu hcu
  exact (map_ne_zero φ).2 (hc.1.1 cu hcu).2

/-- A checked certificate's root-sum terms are nonzero at every root: `rootOkG`'s
`S·A − B = R·Q` with `B ≠ 0` gives `S(α)·A(α) = φ B ≠ 0` at each root `α` of `R`. So no root-sum
term is identically `0`, and `RootBranches` never asks for a logarithm of `0`. -/
theorem rootArg_ne_zero (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (φ : Lvl n →+* M z₀) :
    ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 := by
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro rs hrs α hα
  have h := hc.1.2 rs hrs
  let _ : Differential (Lvl n) := ⟨T.D⟩
  simp only [rootSumOk, Run.rootOkG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, -⟩, -⟩, -⟩, hB⟩, -⟩, -⟩, hinv⟩, -⟩ := h
  classical
  set Rq := CompPoly.CPolynomial.toPoly rs.R with hRq
  have hRq0 : Rq ≠ 0 := by
    rw [hRq, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hR0
  have hQL : (algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ) = φ.comp (Rat.castHom (Lvl n)) :=
    RingHom.ext_rat _ _
  have hRpm : Run.pm φ (Run.toK (Lvl n) rs.R) = Rq.map ((algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ)) := by
    rw [Run.pm, Run.toPoly_toK, Polynomial.map_map, hQL]
  have hα' : α ∈ (Rq.map (algebraMap ℚ ℂ)).roots := by
    have := hα; simp only [rootsC] at this; convert Multiset.mem_toFinset.1 this
  have hr : (Run.pm φ (Run.toK (Lvl n) rs.R)).eval (algebraMap ℂ (M z₀) α) = 0 := by
    have hP : Rq.map (algebraMap ℚ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hRq0
    have h0 : (Rq.map (algebraMap ℚ ℂ)).eval α = 0 := ((Polynomial.mem_roots hP).mp hα').eq_zero
    rw [hRpm, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  have h1 := congrArg (fun p => (Run.pm φ p).eval (algebraMap ℂ (M z₀) α)) hinv
  simp only [Run.pm_sub, Run.pm_mul, Run.pm_C, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, hr, zero_mul] at h1
  have hSA := sub_eq_zero.mp h1
  intro h0
  apply (map_ne_zero φ).mpr hB
  rw [← hSA]
  have : (Run.pm φ rs.S).eval (algebraMap ℂ (M z₀) α) = rootArg z₀ φ rs α := rfl
  rw [this, h0, zero_mul]

/-! ### M-1(b): an `integral` answer with no real point where ADR 0026's conditions hold -/

/-- `−(x² + 1)`: negative at every real point, so ADR 0026's condition on `log(−(x² + 1))` holds
nowhere on `ℝ` (A5a-NV and A5a-R never apply). -/
def negq : Expr := .neg (.add (.mul .x .x) (.rat 1))

/-- The point `2i`, where `−(z² + 1) = 3`. -/
def zI : ℂ := 2 * Complex.I

theorem cval_negq : cval (toK negq) = fun z => -(z * z + 1) := by
  funext z; simp [toK, negq, cval]

theorem cval_negq_zI : cval (toK negq) zI = 3 := by
  rw [cval_negq, zI]; ring_nf; rw [Complex.I_sq]; norm_num

/-- The principal logarithm of `−(z² + 1)`, analytic at `2i`. -/
theorem lnegq_analytic : AnalyticAt ℂ (Lprin (toK negq)) zI := by
  have ha : AnalyticAt ℂ (cval (toK negq)) zI := by rw [cval_negq]; fun_prop
  exact ha.clog (by rw [cval_negq_zI]; exact Complex.ofReal_mem_slitPlane.2 (by norm_num))

/-- Its derivative at `2i` is `−4i/3 ≠ 0`: the branch is not locally constant. -/
theorem lnegq_deriv_ne : deriv (Lprin (toK negq)) zI ≠ 0 := by
  have hq : HasDerivAt (fun z : ℂ => -(z * z + 1)) (-(1 * zI + zI * 1)) zI :=
    (((hasDerivAt_id zI).mul (hasDerivAt_id zI)).add_const 1).neg
  have hslit : (fun z : ℂ => -(z * z + 1)) zI ∈ Complex.slitPlane := by
    have := cval_negq_zI; rw [cval_negq] at this; rw [this]
    exact Complex.ofReal_mem_slitPlane.2 (by norm_num)
  have hd := hq.clog hslit
  have hfun : Lprin (toK negq) = fun z => Complex.log (-(z * z + 1)) := by
    funext z; simp only [Lprin, cval_negq]
  rw [hfun, hd.deriv]
  have h3 : (-(zI * zI + 1) : ℂ) = 3 := by
    have := cval_negq_zI; rwa [cval_negq] at this
  rw [h3, zI]
  simp [Complex.I_ne_zero]

/-- **The domain:** the `ℤ`-span of the branch's germ (ADR 0041's `ExpDomain.ofClosure`). Its
condition holds because the span has no nonzero constant germ: `n·ℓ = c` gives `n·ℓ′ = 0`, and
`ℓ′(2i) ≠ 0`. -/
theorem negq_span_cond :
    ∀ n : ℤ, algebraMap ℂ (M zI) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt} → n = 0 := by
  apply ofClosure_cond_of_const
  intro c hc
  obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 hc
  have hd := congrArg (fun g : M zI => g′) hk
  simp only [map_zsmul, const_deriv] at hd
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_smul] at hk
    exact (map_eq_zero_iff _ (algebraMap ℂ (M zI)).injective).1 hk.symm
  · exfalso
    have h0 : (mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt)′ = 0 := by
      rw [zsmul_eq_mul] at hd
      exact (mul_eq_zero.1 hd).resolve_left (by exact_mod_cast hk0)
    rw [deriv_mk] at h0
    have hdA : AnalyticAt ℂ (deriv (Lprin (toK negq))) zI := lnegq_analytic.deriv
    exact mk_ne_zero _ hdA lnegq_deriv_ne h0

/-- The domain at `2i` generated by the principal branch of `log(−(z² + 1))`. -/
def negqDom : ExpDomain zI :=
  ExpDomain.ofClosure zI {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt}
    (by rintro _ rfl; exact ⟨_, lnegq_analytic, rfl⟩) negq_span_cond

theorem negq_logs : ∀ a, ExprK.log a ∈ (toK (.log negq)).subterms → a = toK negq := by
  intro a ha
  simp [toK, negq, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  rw [ha]; rfl

/-- **M-1(b): the instance.** For `log(−(x² + 1))` (on which `integrateExpr` answers `integral`;
`Test`'s `#guard`), at the non-real point `2i`, the principal branches and `negqDom` meet
`kbridge`'s four hypotheses, so `e` is defined there and the run's map `φ` exists
(`rep_exists_of_kbridge`): A5a's integrand-layer hypotheses are satisfiable for this answer. -/
theorem negq_nonvacuous :
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms →
      AnalyticAt ℂ (Lprin a) zI ∧ ∀ᶠ z in 𝓝 zI, Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK (.log negq)).conditions → cvalL Lprin a zI ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) zI,
      mk zI (cvalL Lprin a) h.meromorphicAt ∈ negqDom.A) ∧
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (Lprin a) zI,
      mk zI (Lprin a) h.meromorphicAt ∈ negqDom.A) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha _ => ?_⟩
  · obtain rfl := negq_logs a ha
    refine ⟨lnegq_analytic, ?_⟩
    have hc : AnalyticAt ℂ (cval (toK negq)) zI := by rw [cval_negq]; fun_prop
    have hne : ∀ᶠ z in 𝓝 zI, cval (toK negq) z ≠ 0 :=
      hc.continuousAt.eventually_ne (by rw [cval_negq_zI]; norm_num)
    filter_upwards [hne] with z hz
    rw [cvalL_Lprin, Lprin, Complex.exp_log hz]
  · simp [toK, negq, ExprK.conditions, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  · simp [toK, negq, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  · obtain rfl := negq_logs a ha
    exact AddSubgroup.subset_closure rfl

/-- **M-1(b), for the run's answers.** Every `integral` answer of `integrateExpr` on
`log(−(x² + 1))` has, at `2i`, a branch choice with a domain and the run's map: every hypothesis
of A5a but the antiderivative's branches, which exist exactly at the points `branch_exists_iff`
allows (argued for this answer; proved at A6). -/
theorem negq_integral_nonvacuous (rc : RepCert) (o : RepOut) (h : repOf (.log negq) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (_hr : integrateExpr (.log negq) = .ran rc o h (.integral c hc)) :
    (Expr.log negq).Defined negqDom.toExpLog (X zI) ∧ ∃ φ : Lvl o.n →+* M zI,
      IsRep (Expr.log negq).subterms o.T o.vals negqDom.toExpLog (X zI) φ ∧
        φ o.top = (Expr.log negq).eval negqDom.toExpLog (X zI) := by
  obtain ⟨hL, hnz, hexp, hlogA⟩ := negq_nonvacuous
  exact rep_exists_of_kbridge _ rc o h zI Lprin negqDom hL hnz hexp hlogA

end Risch.Analytic
