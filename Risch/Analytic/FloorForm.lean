import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage A6d-1b: the floor-and-period formula for the trig route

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

Definitions and statements signed off by the lead (ADR 0069 §15, 2026-12-15).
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

/-! ### Helpers -/

/-- A local form of Mathlib's `hasDerivAt_of_hasDerivAt_of_ne`: the derivative near `x` (not at `x`), `f` and `g`
continuous at `x`. -/
theorem hasDerivAt_of_eventually_ne {f g : ℝ → ℝ} {x : ℝ} (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have hR : ∀ᶠ y in 𝓝[>] x, HasDerivAt f (g y) y :=
    nhdsWithin_mono _ (fun y (hy : x < y) => ne_of_gt hy) hd
  have hL : ∀ᶠ y in 𝓝[<] x, HasDerivAt f (g y) y :=
    nhdsWithin_mono _ (fun y (hy : y < x) => ne_of_lt hy) hd
  have A : HasDerivWithinAt f (g x) (Set.Ici x) x := by
    have hs : {y | x < y ∧ HasDerivAt f (g y) y} ∈ 𝓝[>] x := by
      filter_upwards [hR, self_mem_nhdsWithin] with y h1 h2 using ⟨h2, h1⟩
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := {y | x < y ∧ HasDerivAt f (g y) y})
      (fun y hy => hy.2.differentiableAt.differentiableWithinAt) hf.continuousWithinAt hs ?_
    exact (tendsto_inf_left hg).congr' (by filter_upwards [hR] with y hy using hy.deriv.symm)
  have B : HasDerivWithinAt f (g x) (Set.Iic x) x := by
    have hs : {y | y < x ∧ HasDerivAt f (g y) y} ∈ 𝓝[<] x := by
      filter_upwards [hL, self_mem_nhdsWithin] with y h1 h2 using ⟨h2, h1⟩
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := {y | y < x ∧ HasDerivAt f (g y) y})
      (fun y hy => hy.2.differentiableAt.differentiableWithinAt) hf.continuousWithinAt hs ?_
    exact (tendsto_inf_left hg).congr' (by filter_upwards [hL] with y hy using hy.deriv.symm)
  simpa using B.union A

/-- The floor's argument. -/
def floorArg (q : ℚ) (x : ℝ) : ℝ := (q * x + Real.pi) / (2 * Real.pi)

theorem floorArg_continuous (q : ℚ) : Continuous (floorArg q) := by unfold floorArg; fun_prop

/-- The chart points are exactly where the floor's argument is an integer. -/
theorem cos_eq_zero_iff_floorArg (q : ℚ) (x : ℝ) :
    Real.cos (q * x / 2) = 0 ↔ ∃ k : ℤ, floorArg q x = k := by
  rw [Real.cos_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    unfold floorArg; push_cast
    rw [div_eq_iff (by positivity)]; linarith
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    unfold floorArg at hk
    rw [div_eq_iff (by positivity)] at hk; push_cast; linarith

/-- Off the chart points the floor is locally constant. -/
theorem floor_eventually {q : ℚ} {x : ℝ} (hc : Real.cos (q * x / 2) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ⌊floorArg q y⌋ = ⌊floorArg q x⌋ := by
  have hni : ∀ k : ℤ, floorArg q x ≠ k := fun k hk => hc ((cos_eq_zero_iff_floorArg q x).2 ⟨k, hk⟩)
  have h1 : (⌊floorArg q x⌋ : ℝ) < floorArg q x := lt_of_le_of_ne (Int.floor_le _) (hni _).symm
  have h2 : floorArg q x < ⌊floorArg q x⌋ + 1 := Int.lt_floor_add_one _
  have hev : ∀ᶠ y in 𝓝 x, floorArg q y ∈ Set.Ioo (⌊floorArg q x⌋ : ℝ) (⌊floorArg q x⌋ + 1) :=
    (floorArg_continuous q).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩)
  filter_upwards [hev] with y hy
  rw [Int.floor_eq_iff]; exact ⟨hy.1.le, hy.2⟩

/-- **A6d-1b-G.** For `q > 0`, `H` differentiable on `ℝ` with limits `Lm` at `−∞` and `Lp` at `+∞`, and `f` continuous
with `f x = H′(tan(qx/2))·(q/2)(1 + tan²(qx/2))` off the chart points: `floorForm H Lm (Lp − Lm) q` has derivative `f`
at **every** `x`. -/
theorem floorForm_hasDerivAt {q : ℚ} (hq : 0 < q) {H h f : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) {Lm Lp : ℝ}
    (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)) (hf : Continuous f)
    (hpull : ∀ x, Real.cos (q * x / 2) ≠ 0 →
      f x = h (Real.tan (q * x / 2)) * (q / 2 * (1 + Real.tan (q * x / 2) ^ 2))) :
    ∀ x, HasDerivAt (floorForm H Lm (Lp - Lm) q) (f x) x := by
  set P := Lp - Lm with hP
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi : 0 < Real.pi := Real.pi_pos
  -- off the chart points
  have hnc : ∀ x, Real.cos (q * x / 2) ≠ 0 → HasDerivAt (floorForm H Lm P q) (f x) x := by
    intro x hc
    have hlin : HasDerivAt (fun y : ℝ => (q : ℝ) * y / 2) ((q : ℝ) / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).div_const 2
    have htan0 := Real.hasDerivAt_tan hc
    have htan : HasDerivAt (fun y => Real.tan (q * y / 2)) (1 / Real.cos (q * x / 2) ^ 2 * ((q : ℝ) / 2)) x := by
      have := HasDerivAt.comp (h₂ := Real.tan) x htan0 hlin
      exact this
    have hcomp := (hH (Real.tan (q * x / 2))).comp x htan
    have hev : floorForm H Lm P q =ᶠ[𝓝 x] fun y => H (Real.tan (q * y / 2)) + P * ⌊floorArg q x⌋ := by
      have hcos : ∀ᶠ y in 𝓝 x, Real.cos (q * y / 2) ≠ 0 :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).continuousAt
          (x := x)).eventually_ne hc
      filter_upwards [floor_eventually hc, hcos] with y hy hcy
      simp only [floorForm, hcy, ↓reduceIte]
      rw [← hy]; rfl
    rw [hpull x hc]
    refine ((hcomp.add_const (P * ⌊floorArg q x⌋)).congr_deriv ?_).congr_of_eventuallyEq hev
    have h1 : 1 / Real.cos (q * x / 2) ^ 2 = 1 + Real.tan (q * x / 2) ^ 2 := by
      rw [← Real.inv_one_add_tan_sq hc, one_div, inv_inv]
    rw [h1]; ring
  intro x
  by_cases hc : Real.cos (q * x / 2) = 0
  swap
  · exact hnc x hc
  obtain ⟨K, hK⟩ := (cos_eq_zero_iff_floorArg q x).1 hc
  have hfx : ⌊floorArg q x⌋ = K := by rw [hK, Int.floor_intCast]
  -- the floor's argument near `x`
  have hfa : ∀ y, floorArg q y = K + q * (y - x) / (2 * Real.pi) := fun y => by
    unfold floorArg at hK ⊢
    rw [← hK]; field_simp; ring
  have hnear : ∀ᶠ y in 𝓝 x, |q * (y - x) / (2 * Real.pi)| < 1 := by
    have hc0 : Continuous fun y : ℝ => |(q : ℝ) * (y - x) / (2 * Real.pi)| := by fun_prop
    exact hc0.continuousAt.eventually_lt continuousAt_const (by simp)
  -- other chart points are away from `x`
  have hother : ∀ᶠ y in 𝓝[≠] x, Real.cos (q * y / 2) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hyx hcy
    obtain ⟨k, hk⟩ := (cos_eq_zero_iff_floorArg q y).1 hcy
    rw [hfa] at hk
    have hne : (q : ℝ) * (y - x) / (2 * Real.pi) ≠ 0 := by
      have : y - x ≠ 0 := sub_ne_zero.2 hyx
      positivity
    rw [abs_lt] at hy
    have h1 : ((k : ℝ) - K) = q * (y - x) / (2 * Real.pi) := by linarith
    have h2 : (k : ℝ) - K < 1 := by linarith
    have h3 : -1 < (k : ℝ) - K := by linarith
    have h4 : k - K = 0 := by
      have : (k - K : ℤ) < 1 := by exact_mod_cast h2
      have : -1 < (k - K : ℤ) := by exact_mod_cast h3
      omega
    exact hne (by rw [← h1]; exact_mod_cast (show ((k - K : ℤ) : ℝ) = 0 by rw [h4]; simp))
  refine hasDerivAt_of_eventually_ne (by filter_upwards [hother] with y hy using hnc y hy) ?_ hf.continuousAt
  -- continuity at the chart point: both one-sided limits are `Lm + P·K`
  have hval : floorForm H Lm P q x = Lm + P * K := by
    simp only [floorForm, hc, ↓reduceIte]; rw [show ⌊(q * x + Real.pi) / (2 * Real.pi)⌋ = K from hfx]
  have harg : (q : ℝ) * x / 2 = Real.pi / 2 + (K - 1) * Real.pi := by
    have := hfa x; unfold floorArg at hK
    rw [div_eq_iff (by positivity)] at hK; linarith
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic, ← continuousWithinAt_Ioi_iff_Ici]
  constructor
  · -- from the left: `tan → +∞`, floor `K − 1`
    have hfl : ∀ᶠ y in 𝓝[<] x, floorForm H Lm P q y = H (Real.tan (q * y / 2 - (K - 1) * Real.pi)) + P * (K - 1) := by
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hyx
      have hyx' : y < x := hyx
      have hcy : Real.cos (q * y / 2) ≠ 0 := by
        intro h0
        obtain ⟨k, hk⟩ := (cos_eq_zero_iff_floorArg q y).1 h0
        rw [hfa] at hk; rw [abs_lt] at hy
        have hneg : (q : ℝ) * (y - x) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos _ (by positivity); nlinarith
        have : (K : ℝ) - 1 < k ∧ (k : ℝ) < K := ⟨by linarith, by linarith⟩
        have h1 : (K - 1 : ℤ) < k := by exact_mod_cast this.1
        have h2 : k < K := by exact_mod_cast this.2
        omega
      have hfloor : ⌊floorArg q y⌋ = K - 1 := by
        rw [Int.floor_eq_iff, hfa]; rw [abs_lt] at hy
        have hneg : (q : ℝ) * (y - x) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos _ (by positivity); nlinarith
        push_cast; constructor <;> linarith
      simp only [floorForm, hcy, ↓reduceIte]
      rw [show ⌊(q * y + Real.pi) / (2 * Real.pi)⌋ = K - 1 from hfloor,
        show ((K - 1 : ℤ) : ℝ) = K - 1 by push_cast; ring]
      congr 2
      exact (Real.tan_periodic.sub_int_mul_eq (K - 1)).symm.trans (by push_cast; ring_nf)
    have harg' : ∀ y, (q : ℝ) * y / 2 - (K - 1) * Real.pi = Real.pi / 2 + q * (y - x) / 2 := fun y => by
      linarith [harg]
    have hlim : Tendsto (fun y : ℝ => (q : ℝ) * y / 2 - (K - 1) * Real.pi) (𝓝[<] x) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc0 : Continuous fun y : ℝ => (q : ℝ) * y / 2 - (K - 1) * Real.pi := by fun_prop
        have := hc0.continuousAt (x := x)
        rw [ContinuousAt, harg' x, sub_self, mul_zero, zero_div, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
        rw [harg' y]; rw [Set.mem_Iio]
        have : (q : ℝ) * (y - x) / 2 < 0 := by
          apply div_neg_of_neg_of_pos _ (by norm_num); nlinarith
        linarith
    have ht := (hp.comp Real.tendsto_tan_pi_div_two).comp hlim
    have ht' := ht.add_const (P * ((K : ℝ) - 1))
    have hFx : floorForm H Lm P q x = Lp + P * ((K : ℝ) - 1) := by rw [hval, hP]; ring
    rw [ContinuousWithinAt, hFx]
    exact ht'.congr' (by filter_upwards [hfl] with y hy using hy.symm)
  · -- from the right: `tan → −∞`, floor `K`
    have hfr : ∀ᶠ y in 𝓝[>] x, floorForm H Lm P q y = H (Real.tan (q * y / 2 - K * Real.pi)) + P * K := by
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hyx
      have hyx' : x < y := hyx
      have hpos : 0 < (q : ℝ) * (y - x) / (2 * Real.pi) := by
        apply div_pos _ (by positivity); nlinarith
      have hcy : Real.cos (q * y / 2) ≠ 0 := by
        intro h0
        obtain ⟨k, hk⟩ := (cos_eq_zero_iff_floorArg q y).1 h0
        rw [hfa] at hk; rw [abs_lt] at hy
        have : (K : ℝ) < k ∧ (k : ℝ) < K + 1 := ⟨by linarith, by linarith⟩
        have h1 : K < k := by exact_mod_cast this.1
        have h2 : k < K + 1 := by exact_mod_cast this.2
        omega
      have hfloor : ⌊floorArg q y⌋ = K := by
        rw [Int.floor_eq_iff, hfa]; rw [abs_lt] at hy
        constructor <;> linarith
      simp only [floorForm, hcy, ↓reduceIte]
      rw [show ⌊(q * y + Real.pi) / (2 * Real.pi)⌋ = K from hfloor]
      congr 2
      exact (Real.tan_periodic.sub_int_mul_eq K).symm
    have harg'' : ∀ y, (q : ℝ) * y / 2 - K * Real.pi = -(Real.pi / 2) + q * (y - x) / 2 := fun y => by
      linarith [harg]
    have hlim : Tendsto (fun y : ℝ => (q : ℝ) * y / 2 - K * Real.pi) (𝓝[>] x) (𝓝[>] (-(Real.pi / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc0 : Continuous fun y : ℝ => (q : ℝ) * y / 2 - K * Real.pi := by fun_prop
        have := hc0.continuousAt (x := x)
        rw [ContinuousAt, harg'' x, sub_self, mul_zero, zero_div, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        rw [harg'' y]; rw [Set.mem_Ioi]
        have : 0 < (q : ℝ) * (y - x) / 2 := by
          apply div_pos _ (by norm_num); nlinarith
        linarith
    have ht := (hm.comp Real.tendsto_tan_neg_pi_div_two).comp hlim
    have ht' := ht.add_const (P * (K : ℝ))
    rw [ContinuousWithinAt, hval]
    exact ht'.congr' (by filter_upwards [hfr] with y hy using hy.symm)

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

