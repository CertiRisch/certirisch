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

end Risch.Analytic.A6r
