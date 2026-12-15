import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage A6d-1b draft v1 (for sign-off): the floor-and-period formula for the trig route

For a `direct` trig answer on `ℚ(x)` (A6d-1a's class) whose integrand `e` is defined on all of `ℝ`, with `t = tan(qx/2)`
and `H` an antiderivative of the substituted integrand `e_t` on `ℝ_t`:

    F(x) = H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋,   P = H(+∞) − H(−∞),

(at a chart point `cos(qx/2) = 0`, `H(tan …)` is read as `H(−∞)`, its value from the right) is an antiderivative of `e` on
all of `ℝ`, chart points included; the definite integral is `F b − F a` for **every** `a`, `b` (no excluded point, no
lattice term), and the integral over one period is `P`. With Rioboo chains for `H`'s non-real pairs (R1), `P` is explicit:
`π·Σ_α Im α·Σ_k oddSign Pₖ`, read off the chains' leading coefficients.

* **A6d-1b-G** `floorForm_hasDerivAt`: the formula for any `H` with limits at `±∞` and any continuous `f` that pulls back
  to `H′` off the chart points (real analysis only).
* **A6d-1b-L** `tendsto_of_bound`: `H′ = h` with `|h t| ≤ M/(1 + t²)` gives limits at `±∞`.
* **A6d-1b-T** `trig_floor`: the trig instance (A6d-1a's pullback `trig_pullback` and A5b's reads).
* **A6d-1b-P** `trig_period_rioboo`: the period read off the chains.

Proofs `sorry` (plan in ADR 0069 §15). Tests at the end.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Build Risch.Interval

/-- **D-FF (for sign-off).** The floor-and-period formula: `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`, with `Lm` (`H(−∞)`) in
place of `H(tan …)` at a chart point. -/
def floorForm (H : ℝ → ℝ) (Lm P : ℝ) (q : ℚ) (x : ℝ) : ℝ :=
  (if Real.cos (q * x / 2) = 0 then Lm else H (Real.tan (q * x / 2))) +
    P * ⌊(q * x + Real.pi) / (2 * Real.pi)⌋

/-- **A6d-1b-G.** For `q > 0`, `H` differentiable on `ℝ` with limits `Lm` at `−∞` and `Lp` at `+∞`, and `f` continuous
with `f x = H′(tan(qx/2))·(q/2)(1 + tan²(qx/2))` off the chart points: `floorForm H Lm (Lp − Lm) q` has derivative `f`
at **every** `x`. -/
theorem floorForm_hasDerivAt {q : ℚ} (hq : 0 < q) {H h f : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) {Lm Lp : ℝ}
    (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)) (hf : Continuous f)
    (hpull : ∀ x, Real.cos (q * x / 2) ≠ 0 →
      f x = h (Real.tan (q * x / 2)) * (q / 2 * (1 + Real.tan (q * x / 2) ^ 2))) :
    ∀ x, HasDerivAt (floorForm H Lm (Lp - Lm) q) (f x) x := by
  sorry

/-- **A6d-1b-L.** An antiderivative of `h` with `|h t| ≤ M/(1 + t²)` has limits at `±∞`. -/
theorem tendsto_of_bound {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hc : Continuous h) {M : ℝ}
    (hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) : ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) := by
  sorry

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **A6d-1b-T (the trig `direct` answers).** For `routeTrig3`'s `direct` `integral` answer on `ℚ(x)` with `q > 0`, `e`
defined at every real point (`KHypsK` everywhere) and `e_t`'s conditions on all of `ℝ_t`, and any antiderivative `H` of
`e_t` on `ℝ_t`: `H` has limits `Lm`, `Lp` at `±∞`; `floorForm H Lm (Lp − Lm) q` is an antiderivative of `Re e` on all of
`ℝ`; every definite integral is its difference; and the integral over one period is `Lp − Lm`. -/
theorem trig_floor (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t)
    {H : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (realValAt t p.et) t) :
    ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) ∧
      (∀ x : ℝ, HasDerivAt (floorForm H Lm (Lp - Lm) p.q) (cvalL L e x).re x) ∧
      (∀ a b : ℝ, ∫ x in a..b, (cvalL L e x).re =
        floorForm H Lm (Lp - Lm) p.q b - floorForm H Lm (Lp - Lm) p.q a) ∧
      ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm := by
  sorry

/-- **D-OS.** A polynomial's contribution to `arctan`'s change along `ℝ`: `±1` for odd degree (the leading coefficient's
sign), `0` otherwise. -/
def oddSign (P : ℝ[X]) : ℝ := if Odd P.natDegree then SignType.sign P.leadingCoeff else 0

/-- **A6d-1b-P (the period, explicit).** With the hypotheses of R-F on `J = ℝ` with no excluded point (chains for every
non-real pair of the certificate of `e_t`, `S_α = A + iB` on `ℝ`): the real form with Rioboo's arguments has limits at
`±∞`, and their difference is `π·Σ_rs Σ_{α non-real} Im α·Σ_k oddSign Pₖ`. -/
theorem trig_period_rioboo (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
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
    ∃ Lm Lp, Tendsto (realForm c V U S (fun rs α x => -atanSum (Ps rs α) x)) atBot (𝓝 Lm) ∧
      Tendsto (realForm c V U S (fun rs α x => -atanSum (Ps rs α) x)) atTop (𝓝 Lp) ∧
      Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        α.im * ((Ps rs α).map oddSign).sum).sum := by
  sorry

end Risch.Analytic.A6r

/-! ## Tests (draft) -/

namespace Risch.Analytic.A6r.TestsA6d1b

open Risch.Analytic.A6r Filter Topology

/-- **Path test (A6d-1b-G, closed form):** `∫ dx/(2 + cos x)` with `H(t) = (2/√3)·arctan(t/√3)`, `Lm = −π/√3`,
`Lp = π/√3`, `P = 2π/√3`: the classical `(2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ − π/√3`, up to the
constant, is an antiderivative on all of `ℝ`. -/
theorem cos_floor (x : ℝ) :
    HasDerivAt (floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))
      (2 * Real.pi / Real.sqrt 3) 1) (1 / (2 + Real.cos x)) x := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hH : ∀ t, HasDerivAt (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (2 / (t ^ 2 + 3)) t := by
    intro t
    refine (((hasDerivAt_id t).div_const (Real.sqrt 3)).arctan.const_mul (2 / Real.sqrt 3)).congr_deriv ?_
    simp only [id]
    field_simp
    rw [h33]; ring
  have hp : Tendsto (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) atTop
      (𝓝 (Real.pi / Real.sqrt 3)) := by
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const h3)).const_mul (2 / Real.sqrt 3)
    convert this using 1
    · funext t; rfl
    · congr 1; field_simp
  have hm : Tendsto (fun t : ℝ => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) atBot
      (𝓝 (-(Real.pi / Real.sqrt 3))) := by
    have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atBot_div_const h3)).const_mul (2 / Real.sqrt 3)
    convert this using 1
    · funext t; rfl
    · congr 1; field_simp
  have hP : 2 * Real.pi / Real.sqrt 3 = Real.pi / Real.sqrt 3 - -(Real.pi / Real.sqrt 3) := by ring
  rw [hP]
  refine floorForm_hasDerivAt (q := 1) (f := fun x => 1 / (2 + Real.cos x)) (by norm_num) hH hm hp ?_ (fun y hc => ?_) x
  · exact continuous_const.div (continuous_const.add Real.continuous_cos) fun y =>
      ne_of_gt (by have := Real.neg_one_le_cos y; show (0:ℝ) < 2 + Real.cos y; linarith)
  · simp only [Rat.cast_one, one_mul] at hc ⊢
    have hx : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
      rw [show y = 2 * (y / 2) by ring, Real.cos_two_mul]; ring_nf
    have hs : Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    rw [Real.tan_eq_sin_div_cos, hx]
    have hd2 : Real.sin (y / 2) ^ 2 + 3 * Real.cos (y / 2) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg (Real.cos (y / 2)), sq_pos_of_ne_zero hc]
    field_simp
    rw [show Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 * 3 = 2 + (2 * Real.cos (y / 2) ^ 2 - 1) by linarith,
      div_self (by nlinarith [sq_nonneg (Real.cos (y / 2))] : (2 + (2 * Real.cos (y / 2) ^ 2 - 1)) ≠ 0)]
    linarith

/-- **Control:** `H ∘ tan` alone is not continuous at `π` (the classical wrong answer jumps by `−2π/√3`). -/
theorem cos_naive_jump :
    ¬ ContinuousAt (fun x => 2 / Real.sqrt 3 * Real.arctan (Real.tan (x / 2) / Real.sqrt 3)) Real.pi := by
  sorry

/-- **Control:** the period integral is `2π/√3`, while the naive difference `H(tan π) − H(tan 0)` is `0`. -/
theorem cos_period : ∫ x in (0 : ℝ)..2 * Real.pi, 1 / (2 + Real.cos x) = 2 * Real.pi / Real.sqrt 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cos_floor x)
    ((continuous_const.div (continuous_const.add Real.continuous_cos) fun y =>
      ne_of_gt (by have := Real.neg_one_le_cos y; show (0:ℝ) < 2 + Real.cos y; linarith)).intervalIntegrable _ _)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have f1 : ⌊(2 * Real.pi + Real.pi) / (2 * Real.pi)⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  have f0 : ⌊Real.pi / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast; constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]; linarith
  simp only [floorForm, Rat.cast_one, one_mul, mul_zero, zero_add, zero_div, Real.cos_zero, Real.tan_zero]
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.tan_pi, f1, f0]
  norm_num

/-- **Path test (the chart point `x = π`):** the formula's value there is `Lm + P = π/√3`, the limit from both sides. -/
theorem cos_chart_value :
    floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))
      (2 * Real.pi / Real.sqrt 3) 1 Real.pi = Real.pi / Real.sqrt 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have f1 : ⌊(Real.pi + Real.pi) / (2 * Real.pi)⌋ = 1 := by
    rw [show (Real.pi + Real.pi) / (2 * Real.pi) = 1 by field_simp; ring]; simp
  simp only [floorForm, Rat.cast_one, one_mul]
  rw [Real.cos_pi_div_two, f1]
  simp only [↓reduceIte]
  push_cast; ring

/-- `oddSign` on degrees 1 (both signs) and 2: an odd degree counts its leading sign, an even one nothing. -/
theorem oddSign_X : oddSign (Polynomial.X : ℝ[X]) = 1 := by
  simp [oddSign, Polynomial.natDegree_X]

theorem oddSign_neg_X : oddSign (-Polynomial.X : ℝ[X]) = -1 := by
  simp [oddSign, Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.leadingCoeff_neg]

theorem oddSign_X_sq : oddSign (Polynomial.X ^ 2 : ℝ[X]) = 0 := by
  simp [oddSign]

end Risch.Analytic.A6r.TestsA6d1b
