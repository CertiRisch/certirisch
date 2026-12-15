import Risch.Analytic.Rioboo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Polynomial.Basic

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

/-- **D-FF (signed off, ADR 0069 §15).** The floor-and-period formula: `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`, with `Lm` (`H(−∞)`) in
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
  have hint : MeasureTheory.Integrable h := by
    refine (integrable_inv_one_add_sq.const_mul M).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    calc |h t| ≤ M / (1 + t ^ 2) := hb t
      _ = M * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  exact ⟨_, _, MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ => hH x) hint.integrableOn,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => hH x) hint.integrableOn⟩

/-- `floorForm` steps by `P` over one period `2π/q`. -/
theorem floorForm_period {q : ℚ} (hq : 0 < q) (H : ℝ → ℝ) (Lm P : ℝ) (x : ℝ) :
    floorForm H Lm P q (x + 2 * Real.pi / q) = floorForm H Lm P q x + P := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : (q : ℝ) * (x + 2 * Real.pi / q) / 2 = q * x / 2 + Real.pi := by field_simp
  have hfl : ((q : ℝ) * (x + 2 * Real.pi / q) + Real.pi) / (2 * Real.pi) =
      (q * x + Real.pi) / (2 * Real.pi) + 1 := by field_simp; ring
  simp only [floorForm, harg, hfl, Real.cos_add_pi, neg_eq_zero, Int.floor_add_one, Int.cast_add, Int.cast_one,
    Real.tan_periodic (q * x / 2)]
  ring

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
  obtain ⟨Lm, Lp, hm, hpl⟩ := tendsto_of_bound hH hgc hbound
  have hd := floorForm_hasDerivAt hq hH hm hpl hfc hpull
  refine ⟨Lm, Lp, hm, hpl, hd, fun a b => ?_, fun x₀ => ?_⟩
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hfc.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hfc.intervalIntegrable _ _),
      floorForm_period hq]
    ring

/-- **D-OS.** A polynomial's contribution to `arctan`'s change along `ℝ`: `±1` for odd degree (the leading coefficient's
sign), `0` otherwise. -/
def oddSign (P : ℝ[X]) : ℝ := if Odd P.natDegree then SignType.sign P.leadingCoeff else 0

/-! ### A6d-1b-P helpers: polynomials at `±∞` -/

/-- `N(t)/tⁿ → coeff N n` for `n ≥ deg N`, along a filter where `t⁻¹ → 0` and `t ≠ 0`. -/
theorem tendsto_eval_div_pow {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (h0 : ∀ᶠ t in l, t ≠ 0)
    (N : ℂ[X]) {n : ℕ} (hn : N.natDegree ≤ n) :
    Tendsto (fun t : ℝ => N.eval (t : ℂ) / (t : ℂ) ^ n) l (𝓝 (N.coeff n)) := by
  have hl' : Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hl
    simpa [Function.comp_def] using this
  have hsum : ∀ᶠ t : ℝ in l, N.eval (t : ℂ) / (t : ℂ) ^ n =
      ∑ i ∈ Finset.range (n + 1), N.coeff i * ((t : ℂ)⁻¹) ^ (n - i) := by
    filter_upwards [h0] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hp : (t : ℂ) ^ n = (t : ℂ) ^ i * (t : ℂ) ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [hp, inv_pow]
    field_simp
  have hlim : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range (n + 1), N.coeff i * ((t : ℂ)⁻¹) ^ (n - i)) l
      (𝓝 (∑ i ∈ Finset.range (n + 1), N.coeff i * (0 : ℂ) ^ (n - i))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hl'.pow _)
  have hval : ∑ i ∈ Finset.range (n + 1), N.coeff i * (0 : ℂ) ^ (n - i) = N.coeff n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hin
      have : n - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
      simp [zero_pow this]
    · intro h; exact absurd (Finset.self_mem_range_succ n) h
  rw [hval] at hlim
  exact hlim.congr' (hsum.mono fun t ht => ht.symm)

/-- A nonzero polynomial is eventually nonzero along such a filter. -/
theorem eventually_eval_ne {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (h0 : ∀ᶠ t in l, t ≠ 0)
    {N : ℂ[X]} (hN : N ≠ 0) : ∀ᶠ t : ℝ in l, N.eval (t : ℂ) ≠ 0 := by
  have := (tendsto_eval_div_pow hl h0 N le_rfl).eventually_ne
    (Polynomial.leadingCoeff_ne_zero.2 hN : N.coeff N.natDegree ≠ 0)
  filter_upwards [this] with t ht h
  exact ht (by rw [h, zero_div])

theorem eventually_eval_ne_top {N : ℂ[X]} (hN : N ≠ 0) : ∀ᶠ t : ℝ in atTop, N.eval (t : ℂ) ≠ 0 :=
  eventually_eval_ne tendsto_inv_atTop_zero (eventually_ne_atTop 0) hN

theorem eventually_eval_ne_neg {N : ℂ[X]} (hN : N ≠ 0) : ∀ᶠ t : ℝ in atTop, N.eval ((-t : ℝ) : ℂ) ≠ 0 :=
  tendsto_neg_atTop_atBot.eventually (eventually_eval_ne tendsto_inv_atBot_zero (eventually_ne_atBot 0) hN)

/-- `log‖N(t)‖ − log‖N(−t)‖ → 0` for a nonzero polynomial. -/
theorem tendsto_log_norm_sub {N : ℂ[X]} (hN : N ≠ 0) :
    Tendsto (fun t : ℝ => Real.log ‖N.eval (t : ℂ)‖ - Real.log ‖N.eval ((-t : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have hlc : ‖N.coeff N.natDegree‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hN : N.coeff N.natDegree ≠ 0)
  have h1 := ((tendsto_eval_div_pow tendsto_inv_atTop_zero (eventually_ne_atTop 0) N le_rfl).norm).log hlc
  have h2 := (((tendsto_eval_div_pow tendsto_inv_atBot_zero (eventually_ne_atBot 0) N le_rfl).norm).log
    hlc).comp tendsto_neg_atTop_atBot
  have h := h1.sub h2
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_eval_ne_top hN, eventually_eval_ne_neg hN] with t ht hn1 hn2
  have ht1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have ht2 : ((-t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 ht.ne')
  simp only [Function.comp_apply, norm_div, norm_pow]
  rw [Real.log_div (norm_ne_zero_iff.2 hn1) (pow_ne_zero _ (norm_ne_zero_iff.2 ht1)),
    Real.log_div (norm_ne_zero_iff.2 hn2) (pow_ne_zero _ (norm_ne_zero_iff.2 ht2))]
  have : ‖((-t : ℝ) : ℂ)‖ = ‖(t : ℂ)‖ := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  rw [this]; ring

/-- `log‖W(t)‖ − log‖W(−t)‖ → 0` for `W = N/D` off `D`'s zeros, never `0`. -/
theorem tendsto_log_norm_rat {W : ℝ → ℂ} {N D : ℂ[X]} (hD : D ≠ 0)
    (hW : ∀ t : ℝ, D.eval (t : ℂ) ≠ 0 → W t = N.eval (t : ℂ) / D.eval (t : ℂ)) (hW0 : ∀ t, W t ≠ 0) :
    Tendsto (fun t : ℝ => Real.log ‖W t‖ - Real.log ‖W (-t)‖) atTop (𝓝 0) := by
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := (eventually_eval_ne_top hD).exists
    exact hW0 t (by rw [hW t ht, Polynomial.eval_zero, zero_div])
  have h := (tendsto_log_norm_sub hN).sub (tendsto_log_norm_sub hD)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_eval_ne_top hN, eventually_eval_ne_neg hN, eventually_eval_ne_top hD,
    eventually_eval_ne_neg hD] with t h1 h2 h3 h4
  rw [hW t h3, hW (-t) h4, norm_div, norm_div,
    Real.log_div (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h3),
    Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h4)]
  ring

/-! ### `arctan` of a polynomial at `±∞` -/

theorem tendsto_arctan_poly {Q : ℝ[X]} (hQ : 0 < Q.degree) :
    Tendsto (fun t => Real.arctan (Q.eval t)) atTop (𝓝 ((SignType.sign Q.leadingCoeff : ℝ) * (Real.pi / 2))) := by
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_degree_gt hQ)
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · rw [sign_neg hneg]
    have := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos Q hQ hneg.le)
    simpa [Function.comp_def] using this
  · rw [sign_pos hpos]
    have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q hQ hpos.le)
    simpa [Function.comp_def] using this

/-- `arctan(P(t)) − arctan(P(−t)) → π·oddSign P`. -/
theorem tendsto_arctan_sub (P : ℝ[X]) :
    Tendsto (fun t => Real.arctan (P.eval t) - Real.arctan (P.eval (-t))) atTop (𝓝 (Real.pi * oddSign P)) := by
  by_cases hd : P.degree ≤ 0
  · have hP := Polynomial.eq_C_of_degree_le_zero hd
    have hnd : P.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd
    have hos : oddSign P = 0 := by simp [oddSign, hnd]
    rw [hos, mul_zero]
    refine tendsto_const_nhds.congr fun t => ?_
    rw [hP]; simp
  push Not at hd
  set Pm := P.comp (-Polynomial.X) with hPm
  have hX : (-Polynomial.X : ℝ[X]).natDegree = 1 := by simp
  have hnd : Pm.natDegree = P.natDegree := by rw [hPm, Polynomial.natDegree_comp, hX, mul_one]
  have hdeg : 0 < Pm.degree := by
    have h1 : 0 < P.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 hd
    exact Polynomial.natDegree_pos_iff_degree_pos.1 (hnd ▸ h1)
  have hlcm : Pm.leadingCoeff = P.leadingCoeff * (-1) ^ P.natDegree := by
    rw [hPm, Polynomial.leadingCoeff_comp (by rw [hX]; norm_num)]
    simp
  have h := (tendsto_arctan_poly hd).sub (tendsto_arctan_poly hdeg)
  have hev : ∀ t, Real.arctan (P.eval t) - Real.arctan (Pm.eval t) =
      Real.arctan (P.eval t) - Real.arctan (P.eval (-t)) := fun t => by
    rw [hPm, Polynomial.eval_comp]; simp
  refine (h.congr hev).congr' (Eventually.of_forall fun _ => rfl) |>.trans (le_of_eq ?_)
  rw [hlcm]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_degree_gt hd)
  rcases Nat.even_or_odd P.natDegree with he | ho
  · have hos : oddSign P = 0 := by simp [oddSign, Nat.not_odd_iff_even.2 he]
    rw [he.neg_one_pow, mul_one, hos, mul_zero, sub_self]
  · have hos : oddSign P = SignType.sign P.leadingCoeff := by simp [oddSign, ho]
    rw [ho.neg_one_pow, hos]
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [sign_neg hneg, sign_pos (by linarith : 0 < P.leadingCoeff * -1)]; push_cast; ring_nf
    · rw [sign_pos hpos, sign_neg (by linarith : P.leadingCoeff * -1 < 0)]; push_cast; ring_nf

/-! ### Limits of sums of differences -/

theorem tendsto_list_sum_sub {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ l, Tendsto (fun t => f i t - f i (-t)) atTop (𝓝 (L i))) :
    Tendsto (fun t => (l.map fun i => f i t).sum - (l.map fun i => f i (-t)).sum) atTop (𝓝 (l.map L).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons]
    convert h1.add h2 using 2; ring

theorem tendsto_finset_sum_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun t => f i t - f i (-t)) atTop (𝓝 (L i))) :
    Tendsto (fun t => ∑ i ∈ s, f i t - ∑ i ∈ s, f i (-t)) atTop (𝓝 (∑ i ∈ s, L i)) := by
  have := tendsto_finsetSum s h
  simpa [Finset.sum_sub_distrib] using this

/-! ### Rational representatives -/

/-- A complex function given by `N/D` (`D ≠ 0`): analytic, with that value, off `D`'s zeros. -/
def RatC (F : ℂ → ℂ) : Prop :=
  ∃ N D : ℂ[X], D ≠ 0 ∧ ∀ z, D.eval z ≠ 0 → AnalyticAt ℂ F z ∧ F z = N.eval z / D.eval z

theorem ratC_const (a : ℂ) : RatC fun _ => a :=
  ⟨Polynomial.C a, 1, one_ne_zero, fun _ _ => ⟨analyticAt_const, by simp⟩⟩

theorem RatC.add {F G : ℂ → ℂ} (hF : RatC F) (hG : RatC G) : RatC fun z => F z + G z := by
  obtain ⟨N1, D1, hD1, h1⟩ := hF
  obtain ⟨N2, D2, hD2, h2⟩ := hG
  refine ⟨N1 * D2 + N2 * D1, D1 * D2, mul_ne_zero hD1 hD2, fun z hz => ?_⟩
  rw [Polynomial.eval_mul] at hz
  obtain ⟨a1, e1⟩ := h1 z (left_ne_zero_of_mul hz)
  obtain ⟨a2, e2⟩ := h2 z (right_ne_zero_of_mul hz)
  refine ⟨a1.add a2, ?_⟩
  have := left_ne_zero_of_mul hz
  have := right_ne_zero_of_mul hz
  show F z + G z = _
  rw [e1, e2]; simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp

theorem RatC.mul {F G : ℂ → ℂ} (hF : RatC F) (hG : RatC G) : RatC fun z => F z * G z := by
  obtain ⟨N1, D1, hD1, h1⟩ := hF
  obtain ⟨N2, D2, hD2, h2⟩ := hG
  refine ⟨N1 * N2, D1 * D2, mul_ne_zero hD1 hD2, fun z hz => ?_⟩
  rw [Polynomial.eval_mul] at hz
  obtain ⟨a1, e1⟩ := h1 z (left_ne_zero_of_mul hz)
  obtain ⟨a2, e2⟩ := h2 z (right_ne_zero_of_mul hz)
  refine ⟨a1.mul a2, ?_⟩
  show F z * G z = _
  rw [e1, e2]; simp only [Polynomial.eval_mul]; rw [div_mul_div_comm]

theorem ratC_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, RatC (F i)) :
    RatC fun z => ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratC_const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ratC_ratFnC (p : RatFn ℚ) : RatC (AC1.ratFnC p) := by
  refine ⟨p.toRatFunc.num.map (algebraMap ℚ ℂ), p.toRatFunc.denom.map (algebraMap ℚ ℂ),
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 (RatFunc.denom_ne_zero _), fun z hz => ⟨?_, rfl⟩⟩
  exact (AC1.polyQ_analytic _ z).div (AC1.polyQ_analytic _ z) hz

/-- On `ℚ(x)`, every ring hom reading `x` as `z` reads `a` as the germ of one rational function. -/
theorem lvl0_rat {n : ℕ} (hn : n = 0) (a : Lvl n) : ∃ F : ℂ → ℂ, RatC F ∧ ∃ hm : ∀ z, MeromorphicAt F z,
    ∀ z (φ : Lvl n →+* M z), φ (Lvl.x n) = X z → φ a = mk z F (hm z) := by
  subst hn
  refine ⟨AC1.ratFnC a.1, ratC_ratFnC a.1, fun z => AC1.ratFnC_mero a.1 z, fun z φ hx => ?_⟩
  have hext : φ = (AC1.Φ z).comp Frac.toRFHom := by
    apply RingHom.ext; intro b
    refine RingHom.mem_eqLocusField.1
      (Lvl.mem_of_gens (RingHom.eqLocusField φ ((AC1.Φ z).comp Frac.toRFHom)) (fun i => ?_) b)
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi, Lvl.gens_zero, RingHom.mem_eqLocusField, hx]
    show X z = AC1.Φ z (Frac.toRF Frac.X)
    rw [Frac.toRF_X, ← RatFunc.algebraMap_X, AC1.Φ_alg]
    simp [AC1.φQ]
  rw [hext]
  exact (AC1.mk_ratFnC z a.1).symm

/-- On `ℚ(x)`, `S_rs(α)` read through any ring hom reading `x` as `z` is the germ of one rational function. -/
theorem rootArg_rat {n : ℕ} (hn : n = 0) (rs : RootSumX n) (α : ℂ) : ∃ F : ℂ → ℂ, RatC F ∧
    ∃ hm : ∀ z, MeromorphicAt F z,
      ∀ z (φ : Lvl n →+* M z), φ (Lvl.x n) = X z → rootArg z φ rs α = mk z F (hm z) := by
  set Q := CompPoly.CPolynomial.toPoly rs.S
  choose F hF hm hφ using fun i => lvl0_rat hn (Q.coeff i)
  have hmi : ∀ i z, MeromorphicAt (fun w => F i w * α ^ i) z := fun i z =>
    (hm i z).mul (MeromorphicAt.const _ z)
  refine ⟨fun w => ∑ i ∈ Finset.range (Q.natDegree + 1), F i w * α ^ i,
    ratC_sum _ _ fun i _ => (hF i).mul (ratC_const _),
    fun z => MeromorphicAt.fun_sum fun i _ => hmi i z, fun z φ hx => ?_⟩
  rw [rootArg, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le), ← mk_sum_mero z _ _ (fun i => hmi i z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, hφ i z φ hx]
  show mk z (F i) _ * (mk z (fun _ => α) (MeromorphicAt.const α z)) ^ i = _
  rw [mk_pow, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun w => by simp

/-- A representative of a rational germ family on `ℝ` is the rational function off `D`'s zeros. -/
theorem realRep_ratC {V : ℝ → ℂ} {F : ℂ → ℂ} (hF : RatC F) (hm : ∀ z, MeromorphicAt F z)
    {p : ∀ s : ℝ, s ∈ (Set.univ \ ∅ : Set ℝ) → M (s : ℂ)} (hp : ∀ s hs, p s hs = mk (s : ℂ) F (hm s))
    (hV : RealRep (Set.univ \ ∅) p V) :
    ∃ N D : ℂ[X], D ≠ 0 ∧ ∀ t : ℝ, D.eval (t : ℂ) ≠ 0 → V t = N.eval (t : ℂ) / D.eval (t : ℂ) := by
  obtain ⟨N, D, hD, h⟩ := hF
  refine ⟨N, D, hD, fun t ht => ?_⟩
  obtain ⟨g, hg, hpe, hev⟩ := hV t ⟨trivial, Set.notMem_empty t⟩
  obtain ⟨ha, hval⟩ := h t ht
  have heq := eq_nhds_of_mk hg ha (hpe.symm.trans (hp t _))
  rw [hev.self_of_nhds, heq.self_of_nhds, hval]

/-! ### The rational part has no net change -/

/-- The real part of a complex polynomial at real points, as a real polynomial. -/
def rePoly (Q : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i).re * Polynomial.X ^ i

theorem eval_rePoly (Q : ℂ[X]) (t : ℝ) : (rePoly Q).eval t = (Q.eval (t : ℂ)).re := by
  rw [rePoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]; simp

/-- `R(t)/D(t) → 0` for `deg R < deg D`, along a filter where `t⁻¹ → 0` and `t ≠ 0`. -/
theorem tendsto_mod_div {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (h0 : ∀ᶠ t in l, t ≠ 0)
    {Rm D : ℂ[X]} (hD : D ≠ 0) (hRm : Rm.degree < D.degree) :
    Tendsto (fun t : ℝ => Rm.eval (t : ℂ) / D.eval (t : ℂ)) l (𝓝 0) := by
  have hdeg : Rm.degree < D.natDegree := by rwa [← Polynomial.degree_eq_natDegree hD]
  have h1 := tendsto_eval_div_pow hl h0 Rm (Polynomial.natDegree_le_natDegree hRm.le)
  rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg] at h1
  have h2 := tendsto_eval_div_pow hl h0 D le_rfl
  have h := h1.div h2 (Polynomial.leadingCoeff_ne_zero.2 hD : D.coeff D.natDegree ≠ 0)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [h0] with t ht
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 ht)) _ _

/-- If `Re W(t) − Re W(−t)` converges for a rational `W`, its limit is `0`. -/
theorem rat_re_odd_limit {W : ℝ → ℂ} {N D : ℂ[X]} (hD : D ≠ 0)
    (hW : ∀ t : ℝ, D.eval (t : ℂ) ≠ 0 → W t = N.eval (t : ℂ) / D.eval (t : ℂ)) {L : ℝ}
    (hL : Tendsto (fun t => (W t).re - (W (-t)).re) atTop (𝓝 L)) : L = 0 := by
  set Q := N / D with hQ
  set Rm := N % D with hRmdef
  have hdiv : D * Q + Rm = N := EuclideanDomain.div_add_mod N D
  have hRm : Rm.degree < D.degree := Polynomial.degree_mod_lt N hD
  have hRe : Tendsto (fun t : ℝ => (Rm.eval (t : ℂ) / D.eval (t : ℂ)).re) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp
      (tendsto_mod_div tendsto_inv_atTop_zero (eventually_ne_atTop 0) hD hRm)
    simpa [Function.comp_def] using this
  have hRe' : Tendsto (fun t : ℝ => (Rm.eval ((-t : ℝ) : ℂ) / D.eval ((-t : ℝ) : ℂ)).re) atTop (𝓝 0) := by
    have := ((Complex.continuous_re.tendsto 0).comp
      (tendsto_mod_div tendsto_inv_atBot_zero (eventually_ne_atBot 0) hD hRm)).comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def] using this
  set g := rePoly Q - (rePoly Q).comp (-Polynomial.X) with hgdef
  have hgev : ∀ t, g.eval t = (Q.eval (t : ℂ)).re - (Q.eval ((-t : ℝ) : ℂ)).re := fun t => by
    rw [hgdef, Polynomial.eval_sub, Polynomial.eval_comp, eval_rePoly]
    simp only [Polynomial.eval_neg, Polynomial.eval_X]
    rw [eval_rePoly]
  have hsplit : ∀ z : ℂ, D.eval z ≠ 0 → N.eval z / D.eval z = Q.eval z + Rm.eval z / D.eval z := fun z hz => by
    rw [← hdiv]; simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp
  have hg : Tendsto (fun t => g.eval t) atTop (𝓝 L) := by
    have h := (hL.sub hRe).add hRe'
    rw [sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_eval_ne_top hD, eventually_eval_ne_neg hD] with t h1 h2
    rw [hW t h1, hW (-t) h2, hgev, hsplit _ h1, hsplit _ h2, Complex.add_re, Complex.add_re]
    ring
  have hdeg : g.degree ≤ 0 := by
    by_contra hcon
    push Not at hcon
    exact not_tendsto_atTop_of_tendsto_nhds hg.abs (Polynomial.abs_tendsto_atTop g hcon)
  have hconst : ∀ t, g.eval t = 0 := fun t => by
    have h0 : g.eval 0 = 0 := by rw [hgev]; simp
    rw [Polynomial.eq_C_of_degree_le_zero hdeg] at h0 ⊢
    simpa using h0
  have := tendsto_nhds_unique hg (tendsto_const_nhds.congr fun t => (hconst t).symm)
  exact this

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
  classical
  set R := realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) with hRdef
  set g : ℝ → ℝ := fun t => realValAt t e with hgdef
  -- R-F on all of `ℝ`
  have hFTC : ∀ a b : ℝ, ∫ x in a..b, g x = R b - R a := fun a b =>
    realForm_rioboo_integral e rc o h c hc hr Set.univ isOpen_univ isPreconnected_univ (fun s _ => hcond s)
      φ hφ htop ∅ (fun _ _ => Eventually.of_forall fun _ h => h) V U S hV hU hS
      (fun cu hcu s _ => hU0 cu hcu s) (fun rs hrs α hα s _ => hS0 rs hrs α hα s) A B Ps
      (fun rs hrs α hα him => ⟨(hch rs hrs α hα him).1, fun s _ => (hch rs hrs α hα him).2 s⟩)
      ⟨trivial, Set.notMem_empty a⟩ ⟨trivial, Set.notMem_empty b⟩ (Set.inter_empty _)
  have hgc : Continuous g := continuousOn_univ.1 (integrand_continuousOn e isOpen_univ fun s _ => hcond s)
  obtain ⟨Mb, hMb⟩ := hbound
  have hint : MeasureTheory.Integrable g := by
    refine (integrable_inv_one_add_sq.const_mul Mb).mono' hgc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    calc |g t| ≤ Mb / (1 + t ^ 2) := hMb t
      _ = Mb * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hp : Tendsto R atTop (𝓝 (R 0 + ∫ x in Set.Ioi 0, g x)) := by
    have := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id).const_add (R 0)
    refine this.congr fun t => ?_
    simp only [id, hFTC]; ring
  have hm : Tendsto R atBot (𝓝 (R 0 - ∫ x in Set.Iic 0, g x)) := by
    have := (MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 hint.integrableOn tendsto_id).const_sub (R 0)
    refine this.congr fun t => ?_
    simp only [id, hFTC]; ring
  refine ⟨_, _, hm, hp, ?_⟩
  set Lp := R 0 + ∫ x in Set.Ioi 0, g x
  set Lm := R 0 - ∫ x in Set.Iic 0, g x
  have hsym : Tendsto (fun t => R t - R (-t)) atTop (𝓝 (Lp - Lm)) := hp.sub (hm.comp tendsto_neg_atTop_atBot)
  have hx : ∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs (Lvl.x o.n) = X (s : ℂ) := fun s hs => (hφ s hs).2.1
  -- the log parts
  have hlogU : ∀ cu ∈ c.logs, Tendsto (fun t => Real.log ‖U cu.2 t‖ - Real.log ‖U cu.2 (-t)‖) atTop (𝓝 0) := by
    intro cu hcu
    obtain ⟨F, hF, hFm, hφF⟩ := lvl0_rat ho cu.2
    obtain ⟨N, D, hD, hW⟩ := realRep_ratC hF hFm (fun s hs => hφF s (φ s hs.1) (hx s hs.1)) (hU cu hcu)
    exact tendsto_log_norm_rat hD hW (hU0 cu hcu)
  have hlogS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      Tendsto (fun t => Real.log ‖S rs α t‖ - Real.log ‖S rs α (-t)‖) atTop (𝓝 0) := by
    intro rs hrs α hα
    obtain ⟨F, hF, hFm, hφF⟩ := rootArg_rat ho rs α
    obtain ⟨N, D, hD, hW⟩ := realRep_ratC hF hFm (fun s hs => hφF s (φ s hs.1) (hx s hs.1)) (hS rs hrs α hα)
    exact tendsto_log_norm_rat hD hW (hS0 rs hrs α hα)
  -- the arctangent parts
  have hatan : ∀ Ps' : List ℝ[X], Tendsto (fun t => atanSum Ps' t - atanSum Ps' (-t)) atTop
      (𝓝 (Real.pi * (Ps'.map oddSign).sum)) := fun Ps' => by
    have := tendsto_list_sum_sub Ps' (fun P t => Real.arctan (P.eval t)) (fun P => Real.pi * oddSign P)
      (fun P _ => tendsto_arctan_sub P)
    rw [List.sum_map_mul_left] at this
    exact this
  set Ltot := Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs, α.im * ((Ps rs α).map oddSign).sum).sum
  have hA := tendsto_list_sum_sub c.logs (fun cu t => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 t‖) (fun _ => 0)
    (fun cu hcu => by
      have := (hlogU cu hcu).const_mul ((cu.1 : ℚ) : ℝ)
      rw [mul_zero] at this
      exact this.congr fun t => by ring)
  have hB := tendsto_list_sum_sub c.roots
    (fun rs t => ∑ α ∈ rootsC rs, (α.re * Real.log ‖S rs α t‖ - α.im * -atanSum (Ps rs α) t))
    (fun rs => Real.pi * ∑ α ∈ rootsC rs, α.im * ((Ps rs α).map oddSign).sum)
    (fun rs hrs => by
      have := tendsto_finset_sum_sub (rootsC rs)
        (fun α t => α.re * Real.log ‖S rs α t‖ - α.im * -atanSum (Ps rs α) t)
        (fun α => Real.pi * (α.im * ((Ps rs α).map oddSign).sum))
        (fun α hα => by
          have := ((hlogS rs hrs α hα).const_mul α.re).add ((hatan (Ps rs α)).const_mul α.im)
          rw [mul_zero, zero_add] at this
          refine (this.congr fun t => by ring).trans (le_of_eq (by ring_nf)))
      rw [← Finset.mul_sum] at this
      exact this)
  rw [List.sum_map_mul_left] at hB
  simp only [List.map_const', List.sum_replicate, smul_zero] at hA
  -- the rational part `Re V` has no net change
  obtain ⟨F, hF, hFm, hφF⟩ := lvl0_rat ho c.v
  obtain ⟨N, D, hD, hW⟩ := realRep_ratC hF hFm (fun s hs => hφF s (φ s hs.1) (hx s hs.1)) hV
  have hVt : Tendsto (fun t => (V t).re - (V (-t)).re) atTop (𝓝 ((Lp - Lm) - 0 - Ltot)) := by
    refine ((hsym.sub hA).sub hB).congr fun t => ?_
    simp only [hRdef, realForm]
    ring
  have := rat_re_odd_limit hD hW hVt
  linarith

end Risch.Analytic.A6r

