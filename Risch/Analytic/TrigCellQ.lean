import Risch.Analytic.RiobooTrigQ
import Risch.Analytic.RiobooBoundedQ

/-!
# ADR 0069 §25 (U4): trig answers certified on intervals between singular points (signed off 2026-12-16, §25.8)

For `routeTrig3`'s `direct` answer on `ℚ(x)` (R2Q-T's class, `q > 0`), a `t`-certificate (R2-Q's whole line, R2-H's
half line or R2-B's bounded interval) is pulled back through `t = tan(qx/2)`:
* **T-I** (`trig_cell_*`): on an x-interval `I` with no chart point and `tan(q·I/2)` inside the certificate's domain,
  `x ↦ H(tan(qx/2))` is an antiderivative of the trig integrand `Re e`, and every `∫_a^b` is its difference;
* **T-X** (`trig_chart_cross`): on `I = (x₁, x₂)` containing one chart point `x₀` where `e` is defined, with half-line
  certificates on both sides, `H₊` and `H₋` have limits `Lp` at `+∞` and `Lm` at `−∞`, and the function equal to
  `H₊(tan) − Lp` left of `x₀`, `0` at `x₀`, `H₋(tan) − Lm` right of it, is an antiderivative on `I`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Build Risch.Interval

/-! ## T-I: the pullback of a `t`-antiderivative, off chart points -/

/-- `tan(q·/2)` has derivative `(q/2)(1 + tan²)` where `cos(q·/2) ≠ 0`. -/
theorem hasDerivAt_tan_half {q : ℚ} {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.tan (q * x / 2)) (q / 2 * (1 + Real.tan (q * x / 2) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (q : ℝ) * y / 2) (q / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).div_const 2
  have h2 := (Real.hasDerivAt_tan hcos).comp x h1
  refine HasDerivAt.congr_deriv h2 ?_
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp
  rw [Real.cos_sq_add_sin_sq, mul_one]

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **The pullback (proof-internal).** A `t`-antiderivative of `e_t` on `J_t`, read through `tan(qx/2)`, is an
antiderivative of `Re e` at every `x` off the chart points with `tan(qx/2) ∈ J_t`. -/
theorem trig_pull_deriv (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0) {Jt : Set ℝ} {H : ℝ → ℝ} (hJt : Real.tan (p.q * x / 2) ∈ Jt)
    (hH : ∀ t ∈ Jt, HasDerivAt H (realValAt t p.et) t)
    (hcond : ∀ t ∈ Jt, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t) :
    HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x := by
  have hpb := trig_pullback pr pr2 e p hp rc o h c hc hr ho L D hk hcos (hcond _ hJt)
  rw [hpb, Complex.ofReal_re]
  exact (hH _ hJt).comp x (hasDerivAt_tan_half hcos)

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- The run's answer read off a `routeExpr3` `direct` answer. -/
theorem integrateExpr_of_route3 {pr : Producers} {pr2 : Producers2} {et : Expr} {rc : RepCert} {o : RepOut}
    {h : repOf et rc = .ok o} {c : TowerIntegralCert o.T o.top} {hc : checkTowerIntegral o.T o.top c = true}
    (hr : routeExpr3 pr pr2 et = .base (.base (.direct (.ran rc o h (.integral c hc))))) :
    integrateExpr et = .ran rc o h (.integral c hc) := by
  have h2 := (routeExpr3_base_eq pr pr2 et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 et _ h2).symm
  exact (routeExpr_direct pr et _ h1).symm

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **The cell statement, from any `t`-antiderivative (proof-internal).** On an order-connected `I` with no chart
point and `tan(q·I/2) ⊆ J_t`: the pullback is an antiderivative of `Re e` on `I`, and every `∫_a^b` is its
difference. -/
theorem trig_cell_gen (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x)) (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    {Jt : Set ℝ} {H : ℝ → ℝ} (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ Jt)
    (hH : ∀ t ∈ Jt, HasDerivAt H (realValAt t p.et) t)
    (hcond : ∀ t ∈ Jt, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t) :
    (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
      ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
        H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) := by
  have hd : ∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x := fun x hx =>
    trig_pull_deriv pr pr2 e p hp rc o h c hc hr ho L (D x) (hk x hx) (hcos x hx) (hJt x hx) hH hcond
  refine ⟨hd, fun a ha b hb => ?_⟩
  obtain ⟨hF, -⟩ := trig_family_exists pr pr2 e p hp rc o h c hc hr I L D hk
  have hsub : Set.uIcc a b ⊆ I := hIc.uIcc_subset ha hb
  have hcontRe : ContinuousOn (fun x : ℝ => (cvalL L e x).re) (Set.uIcc a b) := fun x hx =>
    (Complex.continuous_re.continuousAt.comp ((hF x (hsub hx)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx))
    (hcontRe.intervalIntegrable)

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **T-I (whole-line certificate).** -/
theorem trig_cell_lineQ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQL) (hkc : checkRiobooQL p.et c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
      ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
        H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) := by
  intro H
  have _hq := hq
  obtain ⟨hcond, -, hH⟩ := integrateExpr_lineQ p.et rc o h c hc (integrateExpr_of_route3 hr) cert hkc
  exact trig_cell_gen pr pr2 e p hp rc o h c hc hr ho L D hIo hIc hk hcos (Jt := Set.univ)
    (fun _ _ => Set.mem_univ _) (fun t _ => hH t) (fun t _ => hcond t)

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **T-I (half-line certificate).** -/
theorem trig_cell_halfQ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQH) (hkc : checkRiobooQH p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ halfLine cert.b cert.up) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
      ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
        H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) := by
  intro H
  have _hq := hq
  obtain ⟨hcond, -, hH⟩ := integrateExpr_halfQ p.et rc o h c hc (integrateExpr_of_route3 hr) cert hkc
  exact trig_cell_gen pr pr2 e p hp rc o h c hc hr ho L D hIo hIc hk hcos hJt hH hcond

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **T-I (bounded-interval certificate).** -/
theorem trig_cell_boundedQ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQB) (hkc : checkRiobooQB p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ Set.Ioo (cert.b1 : ℝ) cert.b2) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
      ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
        H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) := by
  intro H
  have _hq := hq
  obtain ⟨hcond, -, hH⟩ := integrateExpr_boundedQ p.et rc o h c hc (integrateExpr_of_route3 hr) cert hkc
  exact trig_cell_gen pr pr2 e p hp rc o h c hc hr ho L D hIo hIc hk hcos hJt hH hcond

/-! ## T-X: across a chart point -/

/-- A chart point: `qx₀/2 = π/2 + kπ`. -/
theorem chart_point {q : ℚ} {x₀ : ℝ} (hx₀ : Real.cos (q * x₀ / 2) = 0) :
    ∃ k : ℤ, (q : ℝ) * x₀ / 2 = Real.pi / 2 + k * Real.pi := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hx₀
  exact ⟨k, by rw [hk]; ring⟩

/-- Left of a chart point, `tan(qx/2) → +∞`. -/
theorem tendsto_tan_left {q : ℚ} (hq : 0 < q) {x₀ : ℝ} (hx₀ : Real.cos (q * x₀ / 2) = 0) :
    Tendsto (fun y : ℝ => Real.tan (q * y / 2)) (𝓝[<] x₀) atTop := by
  obtain ⟨k, hk⟩ := chart_point hx₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmap : Tendsto (fun y : ℝ => (q : ℝ) * y / 2 - k * Real.pi) (𝓝[<] x₀) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun y : ℝ => (q : ℝ) * y / 2 - k * Real.pi := by fun_prop
      have hv : (q : ℝ) * x₀ / 2 - k * Real.pi = Real.pi / 2 := by rw [hk]; ring
      have h := this.tendsto x₀
      rw [hv] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Set.mem_Iio] at hy ⊢
      nlinarith
  refine (Real.tendsto_tan_pi_div_two.comp hmap).congr fun y => ?_
  simp only [Function.comp_apply]
  rw [Real.tan_periodic.sub_int_mul_eq]

/-- Right of a chart point, `tan(qx/2) → −∞`. -/
theorem tendsto_tan_right {q : ℚ} (hq : 0 < q) {x₀ : ℝ} (hx₀ : Real.cos (q * x₀ / 2) = 0) :
    Tendsto (fun y : ℝ => Real.tan (q * y / 2)) (𝓝[>] x₀) atBot := by
  obtain ⟨k, hk⟩ := chart_point hx₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmap : Tendsto (fun y : ℝ => (q : ℝ) * y / 2 - (k + 1 : ℤ) * Real.pi) (𝓝[>] x₀)
      (𝓝[>] (-(Real.pi / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun y : ℝ => (q : ℝ) * y / 2 - (k + 1 : ℤ) * Real.pi := by fun_prop
      have hv : (q : ℝ) * x₀ / 2 - (k + 1 : ℤ) * Real.pi = -(Real.pi / 2) := by rw [hk]; push_cast; ring
      have h := this.tendsto x₀
      rw [hv] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Set.mem_Ioi] at hy ⊢
      push_cast
      nlinarith
  refine (Real.tendsto_tan_neg_pi_div_two.comp hmap).congr fun y => ?_
  simp only [Function.comp_apply]
  rw [Real.tan_periodic.sub_int_mul_eq]

/-- A limit at `+∞` from an eventual bound `M/(1 + t²)` on the derivative. -/
theorem limit_atTop_of_bound {H g : ℝ → ℝ} {b : ℝ} (hH : ∀ t, b < t → HasDerivAt H (g t) t)
    (hg : ContinuousOn g (Set.Ioi b)) {T M : ℝ} (hT : b < T) (hb : ∀ t, T < t → |g t| ≤ M / (1 + t ^ 2)) :
    ∃ L, Tendsto H atTop (𝓝 L) := by
  have hint : MeasureTheory.IntegrableOn g (Set.Ioi T) := by
    refine (integrable_inv_one_add_sq.const_mul M).integrableOn.mono' ?_ ?_
    · exact (hg.mono fun t ht => lt_trans hT ht).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      calc |g t| ≤ M / (1 + t ^ 2) := hb t ht
        _ = M * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  exact ⟨_, MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hH t (lt_trans hT ht)) hint⟩

/-- A limit at `−∞` from an eventual bound. -/
theorem limit_atBot_of_bound {H g : ℝ → ℝ} {b : ℝ} (hH : ∀ t, t < b → HasDerivAt H (g t) t)
    (hg : ContinuousOn g (Set.Iio b)) {T M : ℝ} (hT : T < b) (hb : ∀ t, t < T → |g t| ≤ M / (1 + t ^ 2)) :
    ∃ L, Tendsto H atBot (𝓝 L) := by
  have hint : MeasureTheory.IntegrableOn g (Set.Iic (T - 1)) := by
    refine (integrable_inv_one_add_sq.const_mul M).integrableOn.mono' ?_ ?_
    · exact (hg.mono fun t ht => by simp only [Set.mem_Iic] at ht; simp only [Set.mem_Iio]; linarith)
        |>.aestronglyMeasurable measurableSet_Iic
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with t ht
      rw [Real.norm_eq_abs]
      calc |g t| ≤ M / (1 + t ^ 2) := hb t (by simp only [Set.mem_Iic] at ht; linarith)
        _ = M * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  exact ⟨_, MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic
    (fun t ht => hH t (by simp only [Set.mem_Iic] at ht; linarith)) hint⟩

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **T-X (across a chart point).** For `routeTrig3`'s `direct` answer on `ℚ(x)` with `q > 0`, an interval
`(x₁, x₂)` containing one chart point `x₀` (`cos(qx₀/2) = 0`, no other) where `e` is defined, and accepted half-line
certificates on `e_t` for `(b, ∞)` (left of `x₀`) and `(−∞, b′)` (right of `x₀`): the real forms `H₊`, `H₋` read off
them have limits `Lp` at `+∞` and `Lm` at `−∞`, and the function equal to `H₊(tan(qx/2)) − Lp` left of `x₀`, `0` at
`x₀`, and `H₋(tan(qx/2)) − Lm` right of it, is an antiderivative of `Re e` on `(x₁, x₂)`; every `∫_a^b` is its
difference. -/
theorem trig_chart_cross (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {x₁ x₀ x₂ : ℝ}
    (h₁ : x₁ < x₀) (h₂ : x₀ < x₂) (hx₀ : Real.cos (p.q * x₀ / 2) = 0)
    (hcos : ∀ x ∈ Set.Ioo x₁ x₂, x ≠ x₀ → Real.cos (p.q * x / 2) ≠ 0)
    (hk : ∀ x ∈ Set.Ioo x₁ x₂, KHypsK e x L (D x))
    (cp cm : RiobooCertQH) (hkp : checkRiobooQH p.et c cp = true) (hkm : checkRiobooQH p.et c cm = true)
    (hup : cp.up = true) (hdn : cm.up = false)
    (hJp : ∀ x ∈ Set.Ioo x₁ x₀, Real.tan (p.q * x / 2) ∈ halfLine cp.b cp.up)
    (hJm : ∀ x ∈ Set.Ioo x₀ x₂, Real.tan (p.q * x / 2) ∈ halfLine cm.b cm.up) :
    let Hp := realForm c (vFnQ cp.toQ id) (uFnQ c cp.toQ id) (sFnQ c cp.toQ id)
      (fun rs α x => -atanSum (psOfQ c cp.toQ rs α) x)
    let Hm := realForm c (vFnQ cm.toQ id) (uFnQ c cm.toQ id) (sFnQ c cm.toQ id)
      (fun rs α x => -atanSum (psOfQ c cm.toQ rs α) x)
    ∃ Lp Lm, Tendsto Hp atTop (𝓝 Lp) ∧ Tendsto Hm atBot (𝓝 Lm) ∧
      let F := fun x => if x < x₀ then Hp (Real.tan (p.q * x / 2)) - Lp
        else if x = x₀ then 0 else Hm (Real.tan (p.q * x / 2)) - Lm
      (∀ x ∈ Set.Ioo x₁ x₂, HasDerivAt F (cvalL L e x).re x) ∧
        ∀ a ∈ Set.Ioo x₁ x₂, ∀ b ∈ Set.Ioo x₁ x₂, ∫ x in a..b, (cvalL L e x).re = F b - F a := by
  intro Hp Hm
  set I := Set.Ioo x₁ x₂ with hIdef
  have hq' : (0 : ℝ) < p.q := by exact_mod_cast hq
  have hπ := Real.pi_pos
  have hr' := integrateExpr_of_route3 hr
  obtain ⟨hcp, -, hHp⟩ := integrateExpr_halfQ p.et rc o h c hc hr' cp hkp
  obtain ⟨hcm, -, hHm⟩ := integrateExpr_halfQ p.et rc o h c hc hr' cm hkm
  set f : ℝ → ℝ := fun x => (cvalL L e x).re with hfdef
  set g : ℝ → ℝ := fun t => realValAt t p.et with hgdef
  obtain ⟨hF, -⟩ := trig_family_exists pr pr2 e p hp rc o h c hc hr I L D hk
  have hfc : ContinuousOn f I := fun x hx =>
    (Complex.continuous_re.continuousAt.comp ((hF x hx).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  -- a compact neighbourhood of `x₀` in `I`, and a bound for `f` on it
  set δ := min (min ((x₀ - x₁) / 2) ((x₂ - x₀) / 2)) (Real.pi / (2 * p.q)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδ1 : δ ≤ (x₀ - x₁) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (x₂ - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ Real.pi / (2 * p.q) := min_le_right _ _
  have hsubK : Set.Icc (x₀ - δ) (x₀ + δ) ⊆ I := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfc.mono hsubK)
  obtain ⟨k, hk0⟩ := chart_point hx₀
  have hqδ : (p.q : ℝ) * δ / 2 < Real.pi / 2 := by
    have : (p.q : ℝ) * δ ≤ Real.pi / 2 := by
      calc (p.q : ℝ) * δ ≤ p.q * (Real.pi / (2 * p.q)) := by gcongr
        _ = Real.pi / 2 := by field_simp
    linarith
  -- the pullback at `x(t) = (2/q)(arctan t + jπ)`: `|g t| ≤ (2C/q)/(1 + t²)` where `x(t)` lands in `[x₀ − δ, x₀ + δ]`
  have hpullb : ∀ (t : ℝ) (j : ℤ), (2 / (p.q : ℝ)) * (Real.arctan t + j * Real.pi) ∈ Set.Icc (x₀ - δ) (x₀ + δ) →
      (∀ cd ∈ p.et.conditions, cd.RealHoldsAt t) → |g t| ≤ 2 * C / p.q / (1 + t ^ 2) := by
    intro t j hx hct
    set x := (2 / (p.q : ℝ)) * (Real.arctan t + j * Real.pi) with hxdef
    have hqx : (p.q : ℝ) * x / 2 = Real.arctan t + j * Real.pi := by rw [hxdef]; field_simp
    have hcosx : Real.cos (p.q * x / 2) ≠ 0 := by
      rw [hqx, Real.cos_add_int_mul_pi]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Real.cos_arctan_pos t).ne'
    have htanx : Real.tan (p.q * x / 2) = t := by
      rw [hqx, Real.tan_periodic.int_mul j, Real.tan_arctan]
    have hpb := trig_pullback pr pr2 e p hp rc o h c hc hr ho L (D x) (hk x (hsubK hx)) hcosx
      (by rw [htanx]; exact hct)
    have hfx : f x = g t * (p.q / 2 * (1 + t ^ 2)) := by
      simp only [hfdef, hgdef, hpb, Complex.ofReal_re, htanx]
    have hpos : 0 < (p.q : ℝ) / 2 * (1 + t ^ 2) := by positivity
    have hgt : g t = f x / ((p.q : ℝ) / 2 * (1 + t ^ 2)) := by rw [hfx]; field_simp
    rw [hgt, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
    have hfC := hC x hx
    rw [Real.norm_eq_abs] at hfC
    have hk' : 2 * C / p.q * ((p.q : ℝ) / 2 * (1 + t ^ 2)) = C * (1 + t ^ 2) := by field_simp
    rw [hk']
    exact mul_le_mul_of_nonneg_right hfC (by positivity)
  set c₀ := Real.pi / 2 - p.q * δ / 2 with hc₀
  have hc₀1 : 0 < c₀ := by linarith
  have hc₀2 : c₀ < Real.pi / 2 := by have : 0 < (p.q : ℝ) * δ / 2 := by positivity
                                     linarith
  -- the limit of `H₊` at `+∞`
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Tendsto Hp atTop (𝓝 Lp) := by
    have hH : ∀ t : ℝ, (cp.b : ℝ) < t → HasDerivAt Hp (g t) t := fun t ht =>
      hHp t (by simp only [halfLine, hup, ite_true, Set.mem_Ioi]; exact ht)
    have hg : ContinuousOn g (Set.Ioi (cp.b : ℝ)) :=
      integrand_continuousOn p.et isOpen_Ioi fun t ht => hcp t (by simp only [halfLine, hup, ite_true]; exact ht)
    refine limit_atTop_of_bound hH hg (T := max (Real.tan c₀) cp.b + 1) (M := 2 * C / p.q)
      (by linarith [le_max_right (Real.tan c₀) (cp.b : ℝ)]) fun t ht => ?_
    have ht1 : Real.tan c₀ < t := by linarith [le_max_left (Real.tan c₀) (cp.b : ℝ)]
    have ht2 : (cp.b : ℝ) < t := by linarith [le_max_right (Real.tan c₀) (cp.b : ℝ)]
    have hat : c₀ < Real.arctan t := by
      rw [← Real.arctan_tan (by linarith) hc₀2]; exact Real.arctan_strictMono ht1
    refine hpullb t k ⟨?_, ?_⟩ (hcp t (by simp only [halfLine, hup, ite_true, Set.mem_Ioi]; exact ht2))
    · have : x₀ = (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) := by rw [← hk0]; field_simp
      rw [this]
      have : (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) - δ = (2 / (p.q : ℝ)) * (c₀ + k * Real.pi) := by
        rw [hc₀]; field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have : x₀ = (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) := by rw [← hk0]; field_simp
      rw [this]
      have h3 := Real.arctan_lt_pi_div_two t
      have : (2 / (p.q : ℝ)) * (Real.arctan t + k * Real.pi) ≤ (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  -- the limit of `H₋` at `−∞`
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Tendsto Hm atBot (𝓝 Lm) := by
    have hH : ∀ t : ℝ, t < (cm.b : ℝ) → HasDerivAt Hm (g t) t := fun t ht =>
      hHm t (by simp only [halfLine, hdn, Bool.false_eq_true, ite_false, Set.mem_Iio]; exact ht)
    have hg : ContinuousOn g (Set.Iio (cm.b : ℝ)) :=
      integrand_continuousOn p.et isOpen_Iio fun t ht => hcm t (by simp only [halfLine, hdn, Bool.false_eq_true, ite_false]; exact ht)
    refine limit_atBot_of_bound hH hg (T := min (-Real.tan c₀) cm.b - 1) (M := 2 * C / p.q)
      (by linarith [min_le_right (-Real.tan c₀) (cm.b : ℝ)]) fun t ht => ?_
    have ht1 : t < -Real.tan c₀ := by linarith [min_le_left (-Real.tan c₀) (cm.b : ℝ)]
    have ht2 : t < (cm.b : ℝ) := by linarith [min_le_right (-Real.tan c₀) (cm.b : ℝ)]
    have hat : Real.arctan t < -c₀ := by
      rw [← Real.tan_neg] at ht1
      rw [← Real.arctan_tan (by linarith) (by linarith : -c₀ < Real.pi / 2)]
      exact Real.arctan_strictMono ht1
    refine hpullb t (k + 1) ⟨?_, ?_⟩ (hcm t (by simp only [halfLine, hdn, Bool.false_eq_true, ite_false, Set.mem_Iio]; exact ht2))
    · have : x₀ = (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) := by rw [← hk0]; field_simp
      rw [this]
      have h3 := Real.neg_pi_div_two_lt_arctan t
      have : (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) ≤ (2 / (p.q : ℝ)) * (Real.arctan t + ((k + 1 : ℤ) : ℝ) * Real.pi) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      linarith
    · have : x₀ = (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) := by rw [← hk0]; field_simp
      rw [this]
      have : (2 / (p.q : ℝ)) * (Real.pi / 2 + k * Real.pi) + δ = (2 / (p.q : ℝ)) * (Real.pi - c₀ + k * Real.pi) := by
        rw [hc₀]; field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
  refine ⟨Lp, Lm, hLp, hLm, ?_⟩
  intro F
  -- `G y = ∫_{x₀}^y f` is an antiderivative on `I`
  set G : ℝ → ℝ := fun y => ∫ x in x₀..y, f x with hGdef
  have hx₀I : x₀ ∈ I := ⟨h₁, h₂⟩
  have hint : ∀ y ∈ I, IntervalIntegrable f MeasureTheory.volume x₀ y := fun y hy =>
    (hfc.mono (Set.ordConnected_Ioo.uIcc_subset hx₀I hy)).intervalIntegrable
  have hG : ∀ y ∈ I, HasDerivAt G (f y) y := fun y hy =>
    intervalIntegral.integral_hasDerivAt_right (hint y hy) (hfc.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hfc.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hG0 : G x₀ = 0 := intervalIntegral.integral_same
  -- each side: `H(tan) − G` is constant, and its limit at `x₀` fixes the constant
  have side : ∀ (J : Set ℝ) (H : ℝ → ℝ) (Jt : Set ℝ) (Lim : ℝ) (fil : Filter ℝ), IsOpen J → IsPreconnected J →
      J ⊆ I → (∀ y ∈ J, y ≠ x₀) → (∀ y ∈ J, Real.tan (p.q * y / 2) ∈ Jt) →
      (∀ t ∈ Jt, HasDerivAt H (realValAt t p.et) t) → (∀ t ∈ Jt, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t) →
      fil.NeBot → (∀ᶠ y in fil, y ∈ J) → Tendsto (fun y => H (Real.tan (p.q * y / 2))) fil (𝓝 Lim) →
      fil ≤ 𝓝 x₀ → ∀ y ∈ J, H (Real.tan (p.q * y / 2)) - Lim = G y := by
    intro J H Jt Lim fil hJo hJc hJI hJx hJt hH hct hfil hev hlim hfle
    have hd : ∀ y ∈ J, HasDerivAt (fun y => H (Real.tan (p.q * y / 2)) - G y) 0 y := fun y hy => by
      have h1 := trig_pull_deriv pr pr2 e p hp rc o h c hc hr ho L (D y) (hk y (hJI hy))
        (hcos y (hJI hy) (hJx y hy)) (hJt y hy) hH hct
      exact (h1.sub (hG y (hJI hy))).congr_deriv (by simp [hfdef])
    have hconst : ∀ y ∈ J, ∀ z ∈ J, H (Real.tan (p.q * y / 2)) - G y = H (Real.tan (p.q * z / 2)) - G z :=
      fun y hy z hz => hJo.is_const_of_deriv_eq_zero hJc (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hd w hw).deriv) hy hz
    have hGc : Tendsto G fil (𝓝 0) := by
      rw [← hG0]; exact ((hG x₀ hx₀I).continuousAt.tendsto).mono_left hfle
    intro y hy
    have hlim2 : Tendsto (fun z => H (Real.tan (p.q * z / 2)) - G z) fil (𝓝 (Lim - 0)) := hlim.sub hGc
    have hcst : Tendsto (fun z => H (Real.tan (p.q * z / 2)) - G z) fil
        (𝓝 (H (Real.tan (p.q * y / 2)) - G y)) :=
      tendsto_const_nhds.congr' (hev.mono fun z hz => (hconst y hy z hz))
    have := tendsto_nhds_unique hcst hlim2
    linarith
  have hleft := side (Set.Ioo x₁ x₀) Hp (halfLine cp.b cp.up) Lp (𝓝[<] x₀) isOpen_Ioo isPreconnected_Ioo
    (fun y hy => ⟨hy.1, hy.2.trans h₂⟩) (fun y hy => hy.2.ne) hJp hHp hcp inferInstance
    (Ioo_mem_nhdsLT h₁) (hLp.comp (tendsto_tan_left hq hx₀)) nhdsWithin_le_nhds
  have hright := side (Set.Ioo x₀ x₂) Hm (halfLine cm.b cm.up) Lm (𝓝[>] x₀) isOpen_Ioo isPreconnected_Ioo
    (fun y hy => ⟨h₁.trans hy.1, hy.2⟩) (fun y hy => hy.1.ne') hJm hHm hcm inferInstance
    (Ioo_mem_nhdsGT h₂) (hLm.comp (tendsto_tan_right hq hx₀)) nhdsWithin_le_nhds
  have hFG : ∀ y ∈ I, F y = G y := by
    intro y hy
    rcases lt_trichotomy y x₀ with hlt | heq | hgt
    · simp only [F, hlt, ↓reduceIte]; exact hleft y ⟨hy.1, hlt⟩
    · simp only [F, heq, lt_irrefl, ↓reduceIte, hG0]
    · simp only [F, not_lt.2 hgt.le, hgt.ne', ↓reduceIte]; exact hright y ⟨hgt, hy.2⟩
  refine ⟨fun x hx => (hG x hx).congr_of_eventuallyEq ?_, fun a ha b hb => ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hFG y hy
  · rw [hFG a ha, hFG b hb]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hG y (Set.ordConnected_Ioo.uIcc_subset ha hb hy))
      ((hfc.mono (Set.ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable)

end Risch.Analytic.A6r
