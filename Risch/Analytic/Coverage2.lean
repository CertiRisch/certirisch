import Risch.Analytic.Coverage

/-!
# ADR 0068, stage AC-2: analytic coverage, form (b) and the routed `integral` answers

* **AC-2c** `integrateRational_real_all`: `integrateRational`'s answer is one antiderivative on the whole pole-free
  interval, with no excluded points: a log argument `gcd(D, A − a·D′)` divides `D`, and a real zero of `D` inside a
  pole-free interval would make `A/D = f − v′` analytic there while `A(t) ≠ 0`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.Analytic.AC1
open scoped Risch

local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

/-! ## AC-2c: `integrateRational` with no excluded points -/

/-- An `integral` answer of `integrateRational` is `rationalCert f roots` for some `roots`. -/
theorem integrateRational_eq_rationalCert {f : RatFn ℚ} {c : IntegralCert ℚ}
    (h : integrateRational f = .integral c) : ∃ roots, c = rationalCert f roots := by
  simp only [integrateRational, certify] at h
  split_ifs at h
  all_goals (simp only [RationalIntegral.integral.injEq] at h; exact ⟨_, h.symm⟩)

/-- `f = v′ + A/D`, with `A`, `D` coprime and every log argument dividing `D`. -/
theorem integrateRational_logPart {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) :
    f.toRatFunc = c.v.toRatFunc′ + ι (decompose f).2.2.1.toPoly / ι (decompose f).2.2.2.toPoly ∧
      IsCoprime (decompose f).2.2.1.toPoly (decompose f).2.2.2.toPoly ∧
      ∀ aG ∈ c.logs, aG.2.toPoly ∣ (decompose f).2.2.2.toPoly := by
  obtain ⟨roots, rfl⟩ := integrateRational_eq_rationalCert h
  obtain ⟨hf, -, hcop, -, -⟩ := decompose_spec f
  refine ⟨?_, hcop, ?_⟩
  · rw [deriv_rationalCert_v, hf, add_assoc]
  · intro aG haG
    simp only [rationalCert, List.mem_map] at haG
    obtain ⟨a, -, rfl⟩ := haG
    exact Risch.Poly.gcdMonic_dvd_left _ _

/-- A log argument of an `integral` answer has no zero (real or complex) where `f` has no pole. -/
theorem logArg_ne_zero {f : RatFn ℚ} {c : IntegralCert ℚ} (h : integrateRational f = .integral c) {t : ℂ}
    (ht : polyQ f.toRatFunc.denom t ≠ 0) {aG : ℚ × Risch.Poly ℚ} (haG : aG ∈ c.logs) :
    polyQ aG.2.toPoly t ≠ 0 := by
  obtain ⟨hid, hcop, hdvd⟩ := integrateRational_logPart h
  set A := (decompose f).2.2.1.toPoly
  set D := (decompose f).2.2.2.toPoly
  intro hG
  -- `D(t) = 0`
  have hD : polyQ D t = 0 := by
    obtain ⟨q, hq⟩ := hdvd aG haG
    simp only [polyQ] at hG ⊢
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hG, zero_mul]
  -- `A(t) ≠ 0`
  have hA : polyQ A t ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (fun p => polyQ p t) hab
    simp only [polyQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one] at this
    intro h0
    simp only [polyQ] at h0 hD
    rw [h0, hD, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  -- `A/D = f − v′` as germs at `t`, and the right side is analytic there
  have hfA : AnalyticAt ℂ (ratFnC f) t := (polyQ_analytic _ t).div (polyQ_analytic _ t) ht
  have hvA : AnalyticAt ℂ (ratFnC c.v) t := (polyQ_analytic _ t).div (polyQ_analytic _ t) (v_noPole f c h ht)
  have hgerm := congrArg (Φ t) hid
  rw [map_add, Φ_deriv, Φ_div, ← mk_ratFnC, ← mk_ratFnC, deriv_mk, φQ_eq, φQ_eq, div_eq_mul_inv,
    A6.mk_inv' (polyQ_analytic _ t).meromorphicAt, mk_mul, mk_add, mk_eq_mk] at hgerm
  -- on a punctured neighbourhood: `A = (f − v′)·D`
  have hev : polyQ A =ᶠ[𝓝[≠] t] fun z => (ratFnC f z - deriv (ratFnC c.v) z) * polyQ D z := by
    have hDne : ∀ᶠ z in 𝓝[≠] t, polyQ D z ≠ 0 := by
      rcases (polyQ_analytic D t).eventually_eq_zero_or_eventually_ne_zero with hz | hne
      · obtain ⟨-, -, -, hD0, -⟩ := decompose_spec f
        exact absurd (hz.filter_mono nhdsWithin_le_nhds) (polyQ_not_eventually_zero hD0 t)
      · exact hne
    filter_upwards [hgerm, hDne] with z hz hz0
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply] at hz
    rw [hz, add_sub_cancel_left, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hval := AC1.eq_of_punctured (polyQ_analytic A t).continuousAt
    ((hfA.sub hvA.deriv).mul (polyQ_analytic D t)).continuousAt hev
  simp only [Pi.mul_apply] at hval
  rw [hD, mul_zero] at hval
  exact hA hval

/-- **AC-2c.** `integrateRational`'s answer on a pole-free open interval: the log arguments have no zero there, and
`v + Σ aᵢ·log|Gᵢ|` is one antiderivative of `f` on the whole interval (up to one constant). -/
theorem integrateRational_real_all (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    (∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  have hne : ∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
    intro t ht aG haG h0
    have hpC : polyQ f.toRatFunc.denom t ≠ 0 := by rw [polyQ_ofReal]; exact_mod_cast hpole t ht
    exact logArg_ne_zero h hpC haG (by rw [polyQ_ofReal, h0]; simp)
  obtain ⟨-, F, hF, C, hC⟩ := integrateRational_real f c h J hJo hJc hpole
  refine ⟨hne, F, hF, C, fun t ht => hC t ⟨ht, ?_⟩⟩
  rintro ⟨-, aG, haG, h0⟩
  exact hne t ht aG haG h0

end Risch.Analytic.AC2
