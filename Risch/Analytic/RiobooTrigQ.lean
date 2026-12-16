import Risch.Analytic.RiobooCheckQ
import Risch.Analytic.FloorForm
import Risch.Analytic.Improper

/-!
# ADR 0069 stage R2-Q: the whole-line certificate on the trig route (R2Q-T)

R2Q-T `trig_floor_checked`: for `routeTrig3`'s `direct` answer on `e_t` and an accepted whole-line certificate
(`checkRiobooQL`), the real form `H` read off the certificate gives the trig integrand's continuous form
`floorForm H Lm (Lp − Lm) q` on all of `ℝ` (A6d-1b), every definite integral as its difference, and every period
integral `Lp − Lm = π·Σ Im α·Σ oddSign` (I-R's value): no new trust beyond `checkRiobooQL` (composition with
A6d-1b's `trig_floor` and `trig_period_rioboo`). Statement signed off by the lead (ADR 0069 §20.6, 2026-12-16).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Build Risch.Interval

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- The trig route's `e_t` is bounded by `M/(1 + t²)` (A6d-1b's argument in `trig_floor`: `x = 2·arctan t / q` on one
period). -/
theorem trig_bound (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t) :
    ∃ M, ∀ t, |realValAt t p.et| ≤ M / (1 + t ^ 2) := by
  have hq' : (0 : ℝ) < p.q := by exact_mod_cast hq
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hF, -⟩ := trig_family_exists pr pr2 e p hp rc o h c hc hr Set.univ L D (fun s _ => hk s)
  set f : ℝ → ℝ := fun x => (cvalL L e x).re with hfdef
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x =>
    Complex.continuous_re.continuousAt.comp ((hF x trivial).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  set g : ℝ → ℝ := fun t => realValAt t p.et with hgdef
  have hgc : Continuous g := continuousOn_univ.1
    (integrand_continuousOn p.et isOpen_univ fun s _ => hcond s)
  -- the pullback, off the chart points
  have hpull : ∀ x, Real.cos (p.q * x / 2) ≠ 0 →
      f x = g (Real.tan (p.q * x / 2)) * (p.q / 2 * (1 + Real.tan (p.q * x / 2) ^ 2)) := fun x hcos => by
    have := trig_pullback pr pr2 e p hp rc o h c hc hr ho L (D x) (hk x) hcos (hcond _)
    simp only [hfdef, hgdef, this, Complex.ofReal_re]
  -- the bound `|g t| ≤ M/(1 + t²)`
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(Real.pi / p.q)) (b := Real.pi / p.q)).exists_bound_of_continuousOn
    hfc.continuousOn
  have hbound : ∀ t, |g t| ≤ 2 * C / p.q / (1 + t ^ 2) := by
    intro t
    set x := 2 * Real.arctan t / p.q with hx
    have hqx : (p.q : ℝ) * x / 2 = Real.arctan t := by rw [hx]; field_simp
    have hcos : Real.cos (p.q * x / 2) ≠ 0 := by rw [hqx]; exact (Real.cos_arctan_pos t).ne'
    have htan : Real.tan (p.q * x / 2) = t := by rw [hqx, Real.tan_arctan]
    have hxI : x ∈ Set.Icc (-(Real.pi / p.q)) (Real.pi / p.q) := by
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      rw [hx]; constructor
      · rw [le_div_iff₀ hq', neg_mul, div_mul_cancel₀ _ hq'.ne']; linarith
      · rw [div_le_div_iff_of_pos_right hq']; linarith
    have hfx := hpull x hcos
    rw [htan] at hfx
    have hpos : 0 < (p.q : ℝ) / 2 * (1 + t ^ 2) := by positivity
    have hgt : g t = f x / ((p.q : ℝ) / 2 * (1 + t ^ 2)) := by rw [hfx]; field_simp
    rw [hgt, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
    have hfC := hC x hxI
    rw [Real.norm_eq_abs] at hfC
    have hk' : 2 * C / p.q * ((p.q : ℝ) / 2 * (1 + t ^ 2)) = C * (1 + t ^ 2) := by field_simp
    rw [hk']
    exact mul_le_mul_of_nonneg_right hfC (by positivity)

  exact ⟨_, hbound⟩

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **R2Q-T (the trig route, checked on the whole line).** For `routeTrig3`'s `direct` answer on `e_t` (as A6d-1b's
`trig_floor`) and an accepted whole-line certificate on `e_t`: with `H` the real form read off the certificate,
`H` has limits `Lm`, `Lp` at `∓∞` with `Lp − Lm = π·Σ Im α·Σ oddSign` (the arguments' polynomials over `ℚ(√d)`);
`floorForm H Lm (Lp − Lm) q` is an antiderivative of the trig integrand `Re e` on all of `ℝ`; every definite integral
is its difference; and every period integral is `Lp − Lm`. -/
theorem trig_floor_checked (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (cert : RiobooCertQL) (hkc : checkRiobooQL p.et c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) ∧
      Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        α.im * ((psOfQ c cert.toQ rs α).map oddSign).sum).sum ∧
      (∀ x : ℝ, HasDerivAt (floorForm H Lm (Lp - Lm) p.q) (cvalL L e x).re x) ∧
      (∀ a b : ℝ, ∫ x in a..b, (cvalL L e x).re =
        floorForm H Lm (Lp - Lm) p.q b - floorForm H Lm (Lp - Lm) p.q a) ∧
      ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm := by
  intro H
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  have hr' : integrateExpr p.et = .ran rc o h (.integral c hc) := (routeExpr_direct pr p.et _ h1).symm
  obtain ⟨hcond, -, hH⟩ := integrateExpr_lineQ p.et rc o h c hc hr' cert hkc
  obtain ⟨Lm, Lp, hm, hpl, hd, hab, hper⟩ := trig_floor pr pr2 e p hp rc o h c hc hr ho hq L D hk hcond hH
  -- the value, by A6d-1b-P on the certificate's data
  obtain ⟨hv, hll, hlog, hrl, hroot, -, hnzL⟩ := checkRiobooQL_spec hkc
  have hg : gFn p.et o.vals cert.toQ.gen = id := funext fun t => rfl
  obtain ⟨φ, hφ1, hφ2, A, B, hV, hU, hS, hU0, hS0, -, hch⟩ :=
    definiteQ_data p.et rc o h c hc hr' cert.toQ rfl hv hll hlog hrl hroot (J := Set.univ)
      (fun t _ => ⟨fun q hq => hnzL t q hq, hcond t, fun cd hcd => by
        simp [genExpr, RiobooCertQL.toQ, Expr.post, Expr.ins, Expr.conditions, Expr.subterms] at hcd⟩)
  rw [hg] at hV hU hS hU0 hS0 hch
  obtain ⟨Lm', Lp', hm', hp', hval⟩ := trig_period_rioboo p.et rc o h c hc hr' ho hcond
    (trig_bound pr pr2 e p hp rc o h c hc hr ho hq L D hk hcond) φ hφ1 hφ2 _ _ _ hV hU hS
    (fun cu hcu s => hU0 cu hcu s ⟨trivial, Set.notMem_empty s⟩)
    (fun rs hrs α hα s => hS0 rs hrs α hα s ⟨trivial, Set.notMem_empty s⟩) A B (psOfQ c cert.toQ)
    (fun rs hrs α hα him => ⟨(hch rs hrs α hα him).1, fun s => (hch rs hrs α hα him).2 s
      ⟨trivial, Set.notMem_empty s⟩⟩)
  have e1 : Lm = Lm' := tendsto_nhds_unique hm hm'
  have e2 : Lp = Lp' := tendsto_nhds_unique hpl hp'
  exact ⟨Lm, Lp, hm, hpl, by rw [e1, e2]; exact hval, hd, hab, hper⟩

end Risch.Analytic.A6r
