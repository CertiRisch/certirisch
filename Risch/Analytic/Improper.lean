import Risch.Analytic.FloorForm

/-!
# ADR 0069 item 1: improper integrals over `ℝ` (statement form)

* **I-G** `integral_of_bound`: an antiderivative `H` of a continuous `h` with `|h t| ≤ M/(1 + t²)` and limits `Lm`, `Lp`
  at `±∞`: `h` is integrable on `ℝ` and `∫_ℝ h = Lp − Lm`.
* **I-R** `integral_rioboo`: with A6d-1b-P's hypotheses (R-F's on `ℝ`, no excluded point, the bound), `realValAt · e`
  is integrable and `∫_ℝ e = π·Σ_rs Σ_α Im α·Σ_k oddSign Pₖ`.
* **I-T** `trig_period_integral`: on `routeTrig3`'s `direct` answers with A6d-1b-T's hypotheses, the integral of `Re e`
  over any period `[x₀, x₀ + 2π/q]` is `∫_ℝ e_t`, and `e_t` is integrable.

Statements for the lead's sign-off (ADR 0069 §17) before merging.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Build Risch.Interval

/-- **I-G.** An antiderivative of a continuous `h` with `|h t| ≤ M/(1 + t²)` and limits `Lm`, `Lp` at `±∞`: `h` is
integrable on `ℝ` and `∫_ℝ h = Lp − Lm`. -/
theorem integral_of_bound {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hc : Continuous h) {M : ℝ}
    (hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) {Lm Lp : ℝ} (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)) :
    MeasureTheory.Integrable h ∧ ∫ t, h t = Lp - Lm := by
  have hint : MeasureTheory.Integrable h := by
    refine (integrable_inv_one_add_sq.const_mul M).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    calc |h t| ≤ M / (1 + t ^ 2) := hb t
      _ = M * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  exact ⟨hint, MeasureTheory.integral_of_hasDerivAt_of_tendsto hH hint hm hp⟩

/-- **I-R (the improper integral, read off the chains).** With A6d-1b-P's hypotheses: `realValAt · e` is integrable on
`ℝ` and `∫_ℝ e = π·Σ_rs Σ_{α non-real} Im α·Σ_k oddSign Pₖ`. -/
theorem integral_rioboo (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (ho : o.n = 0)
    (hcond : ∀ s : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (hbound : ∃ M, ∀ t, |realValAt t e| ≤ M / (1 + t ^ 2))
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ Set.univ), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ Set.univ), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (hV : RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (Set.univ \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s, U cu.2 s ≠ 0) (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s, S rs α s ≠ 0)
    (A B : RootSumX o.n → ℂ → ℝ[X]) (Ps : RootSumX o.n → ℂ → List ℝ[X])
    (hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (Ps rs α) ∧
      ∀ s, S rs α s = (((A rs α).eval s : ℝ) : ℂ) + (((B rs α).eval s : ℝ) : ℂ) * Complex.I) :
    MeasureTheory.Integrable (fun t => realValAt t e) ∧
      ∫ t, realValAt t e = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        α.im * ((Ps rs α).map oddSign).sum).sum := by
  obtain ⟨Lm, Lp, hm, hp, hdiff⟩ := trig_period_rioboo e rc o h c hc hr ho hcond hbound φ hφ htop V U S hV hU hS hU0 hS0
    A B Ps hch
  set R := realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) with hRdef
  have hFTC : ∀ b : ℝ, ∫ x in (0 : ℝ)..b, realValAt x e = R b - R 0 := fun b =>
    realForm_rioboo_integral e rc o h c hc hr Set.univ isOpen_univ isPreconnected_univ (fun s _ => hcond s)
      φ hφ htop ∅ (fun _ _ => Eventually.of_forall fun _ h => h) V U S hV hU hS
      (fun cu hcu s _ => hU0 cu hcu s) (fun rs hrs α hα s _ => hS0 rs hrs α hα s) A B Ps
      (fun rs hrs α hα him => ⟨(hch rs hrs α hα him).1, fun s _ => (hch rs hrs α hα him).2 s⟩)
      ⟨trivial, Set.notMem_empty 0⟩ ⟨trivial, Set.notMem_empty b⟩ (Set.inter_empty _)
  have hgc : Continuous fun t => realValAt t e :=
    continuousOn_univ.1 (integrand_continuousOn e isOpen_univ fun s _ => hcond s)
  have hH : ∀ t, HasDerivAt R (realValAt t e) t := fun t => by
    have hR' : R = fun b => R 0 + ∫ x in (0 : ℝ)..b, realValAt x e := by
      funext b; rw [hFTC]; ring
    rw [hR']
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt).const_add _
  obtain ⟨Mb, hMb⟩ := hbound
  obtain ⟨hint, hval⟩ := integral_of_bound hH hgc hMb hm hp
  exact ⟨hint, hval.trans hdiff⟩

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **I-T (the trig `direct` answers).** With A6d-1b-T's hypotheses (no antiderivative supplied): `e_t` is integrable
on `ℝ_t`, and the integral of `Re e` over any period `[x₀, x₀ + 2π/q]` is `∫_ℝ e_t`. -/
theorem trig_period_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t)
 :
    MeasureTheory.Integrable (fun t => realValAt t p.et) ∧
      ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et := by
  have hq' : (0 : ℝ) < p.q := by exact_mod_cast hq
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hF, -⟩ := trig_family_exists pr pr2 e p hp rc o h c hc hr Set.univ L D (fun s _ => hk s)
  set f : ℝ → ℝ := fun x => (cvalL L e x).re with hfdef
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x =>
    Complex.continuous_re.continuousAt.comp ((hF x trivial).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  set g : ℝ → ℝ := fun t => realValAt t p.et with hgdef
  have hgc : Continuous g := continuousOn_univ.1
    (integrand_continuousOn p.et isOpen_univ fun s _ => hcond s)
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
  -- an antiderivative of `e_t` on `ℝ_t`
  set H : ℝ → ℝ := fun b => ∫ t in (0 : ℝ)..b, g t with hHdef
  have hH : ∀ t, HasDerivAt H (realValAt t p.et) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  obtain ⟨Lm, Lp, hm, hpl, -, -, hper⟩ := trig_floor pr pr2 e p hp rc o h c hc hr ho hq L D hk hcond hH
  obtain ⟨hint, hval⟩ := integral_of_bound hH hgc hbound hm hpl
  exact ⟨hint, fun x₀ => (hper x₀).trans hval.symm⟩

end Risch.Analytic.A6r
