import Risch.Analytic.TrigRouted
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# ADR 0069 A6d-2b: the trig route's routed answers across chart points

For an even-degree radicand `P` (`deg P = 2k`), the radicand multiplied through,
`cos(qz/2)^{2k}·P(tan(qz/2))`, is entire (homogenized: `Σ pᵢ sinⁱ cos^{2k−i}`) and equals `lc(P)` at the
chart points `cos(qz/2) = 0`. So a branch `W` of its square root continues along any interval where it does
not vanish, chart points included (D-HXA `HypAlongX`), and the families' log forms read in `x` through
`yX = W / cos^k` (D-FX) satisfy A6e-C's conclusion on the whole interval: at non-chart points by the
`t`-level identity read through a local inverse of `tan(q·/2)` (`Complex.arctan`), at chart points by
meromorphy (an identity holding at points accumulating at a chart point holds there), and with `W`'s sign
chosen once on the interval (as A6e-E′'s `e_along_core`).

Definitions `radDeg`, D-HXA, D-FX0 (`yX`; `termsX` is in `TrigRouted.lean`) and D-FX are signed off (lead,
2026-12-16; ADR 0069 §22.5), the statements as amended with `hbr` (§22.11).
-/

open Filter Topology

namespace Risch.Analytic.A6d2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6d Risch.Analytic.A5b Risch.Build Risch.Trig
open Risch.M2I Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.G0 Risch.G0K
open scoped Differential

/-! ## Definitions (ADR 0069 §22.5, signed off 2026-12-16) -/

/-- The radicand's degree (numerator degree; `P` is a polynomial for the families, `checkCurve`). -/
noncomputable def radDeg (P : Lvl 0) : ℕ := (CompPoly.CPolynomial.toPoly (show Frac ℚ from P).1.num).natDegree

/-- **D-HXA.** `W` is a branch along `I` (in `x`) of `w² = cos(qz/2)^{deg P}·P(tan(qz/2))`: analytic at every point
of `I`, chart points included, with the square identity on a punctured neighbourhood (where `tan` is defined). -/
def HypAlongX (q : ℚ) (P : Lvl 0) (I : Set ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ x ∈ I, AnalyticAt ℂ W x ∧
    ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z)

/-- **D-FX0.** The `t`-level `Y` read in `x`: `W / cos^{deg P / 2}`. -/
noncomputable def yX (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  W z / Complex.cos (q * z / 2) ^ (radDeg P / 2)

/-- **D-FX (Hyp).** -/
noncomputable def hypVX {inp : HypInput} (f : HypFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlFn f.odd (tauq q z) * yX q inp.P W z

noncomputable def hypTermsX {inp : HypInput} (f : HypFull inp) (q : ℚ) : LTerms := termsX q (hypTerms f)

/-- **D-FX (HypB).** -/
noncomputable def hypBVX {inp : HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlFn f.w (tauq q z) * yX q inp.P W z

noncomputable def hypBTermsX {inp : HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) : LTerms :=
  termsX q (baseTerms f.base) ++ (nzB f.logs).flatMap fun l =>
    [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) + lvlFn l.b (tauq q z) * yX q inp.P W z),
     (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) - lvlFn l.b (tauq q z) * yX q inp.P W z)]

/-- **D-FX (HypK).** -/
noncomputable def hypKVX {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlKFn σ f.w (tauq q z) * yX q inp.P W z

noncomputable def hypKTermsX {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) : LTerms :=
  termsX q (baseTerms f.base) ++ (nzK f.logs).flatMap fun l =>
    [(σ l.c, fun z => lvlKFn σ l.a (tauq q z) + lvlKFn σ l.b (tauq q z) * yX q inp.P W z),
     (-σ l.c, fun z => lvlKFn σ l.a (tauq q z) - lvlKFn σ l.b (tauq q z) * yX q inp.P W z)]

/-! ## Rational functions of meromorphic functions -/

theorem radDeg_eq (P : Lvl 0) : radDeg P = (numQ P).natDegree := rfl

/-- A polynomial radicand is its numerator as a function. -/
theorem lvlFn_isPoly {P : Lvl 0} (h : isPoly P = true) (z : ℂ) : lvlFn P z = AC1.polyQ (numQ P) z := by
  have h1 : (show Frac ℚ from P).1.toRatFunc = algebraMap (Polynomial ℚ) (RatFunc ℚ) (numQ P) :=
    toRF_of_isPoly h
  simp only [lvlFn, AC1.ratFnC, h1, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, AC1.polyQ,
    Polynomial.map_one, Polynomial.eval_one, div_one]

theorem polyMap_comp_mero {k : Type} [Field k] (σ : k →+* ℂ) (p : Polynomial k) {G : ℂ → ℂ} {z : ℂ}
    (hG : MeromorphicAt G z) : MeromorphicAt (fun w => (p.map σ).eval (G w)) z := by
  have : (fun w => (p.map σ).eval (G w)) =
      fun w => ∑ i ∈ Finset.range (p.natDegree + 1), σ (p.coeff i) * G w ^ i := by
    funext w
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ z).mul (hG.pow i)

theorem lvlFn_comp_mero (a : Lvl 0) {G : ℂ → ℂ} {z : ℂ} (hG : MeromorphicAt G z) :
    MeromorphicAt (fun w => lvlFn a (G w)) z :=
  (polyMap_comp_mero (algebraMap ℚ ℂ) _ hG).div (polyMap_comp_mero (algebraMap ℚ ℂ) _ hG)

theorem lvlKFn_comp_mero {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0)
    {G : ℂ → ℂ} {z : ℂ} (hG : MeromorphicAt G z) : MeromorphicAt (fun w => lvlKFn σ a (G w)) z := by
  have h : (fun w => lvlKFn σ a (G w)) = fun w =>
      ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).map σ).eval (G w) /
      ((CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).map σ).eval (G w) := by
    funext w; simp only [lvlKFn, Polynomial.eval_map]
  rw [h]
  exact (polyMap_comp_mero σ _ hG).div (polyMap_comp_mero σ _ hG)

theorem baseTerms_comp_mero {g : Lvl 0} (c : TowerIntegralCert Tower.base g) {G : ℂ → ℂ} {z : ℂ}
    (hG : MeromorphicAt G z) : ∀ cu ∈ baseTerms c, MeromorphicAt (fun w => cu.2 (G w)) z := by
  intro cu hcu
  rcases mem_baseTerms.1 hcu with ⟨cv, -, rfl⟩ | ⟨rs, -, α, -, rfl⟩
  · exact lvlFn_comp_mero _ hG
  · exact MeromorphicAt.fun_sum fun k _ => (lvlFn_comp_mero _ hG).mul (MeromorphicAt.const _ z)

/-! ## The homogenized radicand (proof-internal) -/

/-- `Σ Nᵢ·sin(qz/2)ⁱ·cos(qz/2)^{d−i}` (`d = deg N`): `cos^d·N(tan)` where `cos ≠ 0`, entire. -/
noncomputable def homRad (q : ℚ) (N : Polynomial ℚ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (N.natDegree + 1),
    (N.coeff i : ℂ) * Complex.sin (q * z / 2) ^ i * Complex.cos (q * z / 2) ^ (N.natDegree - i)

theorem homRad_analytic (q : ℚ) (N : Polynomial ℚ) (z : ℂ) : AnalyticAt ℂ (homRad q N) z := by
  have hl : AnalyticAt ℂ (fun w : ℂ => (q : ℂ) * w / 2) z := (analyticAt_const.mul analyticAt_id).div_const
  unfold homRad
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (analyticAt_const.mul ((Complex.analyticAt_sin.comp hl).pow i)).mul
    ((Complex.analyticAt_cos.comp hl).pow _)

theorem homRad_eq (q : ℚ) (N : Polynomial ℚ) {z : ℂ} (hc : Complex.cos (q * z / 2) ≠ 0) :
    homRad q N z = Complex.cos (q * z / 2) ^ N.natDegree * AC1.polyQ N (tauq q z) := by
  rw [tauq_eq_tan q z hc, Complex.tan_eq_sin_div_cos, AC1.polyQ, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range, Finset.mul_sum, homRad]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpow : Complex.cos (q * z / 2) ^ N.natDegree =
      Complex.cos (q * z / 2) ^ (N.natDegree - i) * Complex.cos (q * z / 2) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hpow, div_pow, eq_ratCast]
  field_simp

theorem homRad_chart (q : ℚ) (N : Polynomial ℚ) (hN : Even N.natDegree) {z : ℂ}
    (hc : Complex.cos (q * z / 2) = 0) : homRad q N z = (N.leadingCoeff : ℂ) := by
  have hs : Complex.sin (q * z / 2) ^ 2 = 1 := by
    have := Complex.sin_sq_add_cos_sq (q * z / 2); rw [hc] at this; simpa using this
  rw [homRad, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_, zero_add, Nat.sub_self, pow_zero,
    mul_one]
  · have hsd : Complex.sin (q * z / 2) ^ N.natDegree = 1 := by
      obtain ⟨m, hm⟩ := hN
      rw [hm, ← two_mul, pow_mul, hs, one_pow]
    rw [hsd, mul_one]
    rfl
  · have : N.natDegree - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    rw [hc, zero_pow this, mul_zero]

theorem homRad_real (q : ℚ) (N : Polynomial ℚ) (x : ℝ) : ∃ r : ℝ, homRad q N x = r := by
  refine ⟨∑ i ∈ Finset.range (N.natDegree + 1),
    (N.coeff i : ℝ) * Real.sin (q * x / 2) ^ i * Real.cos (q * x / 2) ^ (N.natDegree - i), ?_⟩
  rw [homRad]
  push_cast
  rfl

/-- `cos(qz/2)` is nonzero on a punctured neighbourhood of every real point (`q ≠ 0`). -/
theorem cos_ne_punct {q : ℚ} (hq : q ≠ 0) (x : ℝ) :
    ∀ᶠ z in 𝓝[≠] (x : ℂ), Complex.cos (q * z / 2) ≠ 0 := by
  have hl : AnalyticAt ℂ (fun w : ℂ => (q : ℂ) * w / 2) (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id).div_const
  have hA : AnalyticAt ℂ (fun w : ℂ => Complex.cos (q * w / 2)) (x : ℂ) := Complex.analyticAt_cos.comp hl
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have hd : HasDerivAt (fun w : ℂ => Complex.cos (q * w / 2)) (-Complex.sin (q * x / 2) * (q / 2)) x := by
      have h1 : HasDerivAt (fun w : ℂ => (q : ℂ) * w / 2) (q / 2) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul (q : ℂ)).div_const 2
      exact (Complex.hasDerivAt_cos _).comp (x : ℂ) h1
    have hd0 : HasDerivAt (fun w : ℂ => Complex.cos (q * w / 2)) 0 x :=
      (hasDerivAt_const (x : ℂ) (0 : ℂ)).congr_of_eventuallyEq h0
    have heq := hd.unique hd0
    have hc0 : Complex.cos (q * x / 2) = 0 := h0.self_of_nhds
    have hs : Complex.sin (q * x / 2) ^ 2 = 1 := by
      have := Complex.sin_sq_add_cos_sq (q * (x : ℂ) / 2); rw [hc0] at this; simpa using this
    have hq' : (q : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hq) two_ne_zero
    have hs0 : Complex.sin (q * x / 2) = 0 := by
      have := mul_eq_zero.1 (neg_eq_zero.1 (show -(Complex.sin (q * x / 2) * (q / 2)) = 0 by rw [← heq]; ring))
      exact this.resolve_right hq'
    rw [hs0] at hs; simp at hs
  · exact hne

/-! ## A branch of a real, nonvanishing analytic function along a preconnected set -/

/-- `branch_exists` for any function analytic, real on `ℝ` and nonzero on `I`. -/
theorem branch_exists_gen {F : ℂ → ℂ} {I : Set ℝ} (hIc : IsPreconnected I)
    (hF : ∀ x ∈ I, AnalyticAt ℂ F x ∧ F x ≠ 0) (hreal : ∀ x : ℝ, ∃ r : ℝ, F x = r) :
    ∃ W : ℂ → ℂ, ∀ x ∈ I, AnalyticAt ℂ W x ∧ ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = F z := by
  rcases I.eq_empty_or_nonempty with hIe | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => by rw [hIe] at ht; exact absurd ht (Set.notMem_empty t)⟩
  choose r hr using hreal
  have hcont : ContinuousOn r I := fun t ht => by
    have h1 : ContinuousAt (fun s : ℝ => F s) t :=
      (hF t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have h2 : (fun s : ℝ => F s) = fun s => (r s : ℂ) := funext hr
    rw [h2] at h1
    exact (Complex.continuous_re.continuousAt.comp h1).continuousWithinAt.congr (fun s _ => by simp)
      (by simp)
  have hr0 : ∀ t ∈ I, r t ≠ 0 := fun t ht h => (hF t ht).2 (by rw [hr, h]; simp)
  have hpos : ∀ t ∈ I, 0 < r t / r t₀ := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hlt : r t / r t₀ < 0 := lt_of_le_of_ne hneg (div_ne_zero (hr0 t ht) (hr0 t₀ ht₀))
    rcases div_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨s, hs, hs0⟩ := hIc.intermediate_value ht₀ ht hcont ⟨h2.le, h1.le⟩
      exact hr0 s hs hs0
    · obtain ⟨s, hs, hs0⟩ := hIc.intermediate_value ht ht₀ hcont ⟨h1.le, h2.le⟩
      exact hr0 s hs hs0
  set c := Complex.exp (Complex.log (F t₀) / 2)
  have hc : c ^ 2 = F t₀ := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (F t₀) / 2) = Complex.log (F t₀) by
      push_cast; ring, Complex.exp_log (hF t₀ ht₀).2]
  refine ⟨fun z => c * Complex.exp (Complex.log (F z / F t₀) / 2), fun t ht => ?_⟩
  have hW : AnalyticAt ℂ (fun z => F z / F t₀) t := (hF t ht).1.div_const
  have hWs : F t / F t₀ ∈ Complex.slitPlane := by
    rw [hr, hr, ← Complex.ofReal_div]
    exact Complex.ofReal_mem_slitPlane.2 (hpos t ht)
  refine ⟨analyticAt_const.mul ((hW.clog hWs).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hWs)] with z hz
  rw [mul_pow, hc, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (F z / F t₀) / 2) =
    Complex.log (F z / F t₀) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  field_simp [(hF t₀ ht₀).2]

/-! ## A local inverse of `τ_q` at a non-chart real point -/

theorem tauq_periodic {q : ℚ} (hq : q ≠ 0) (m : ℤ) (z : ℂ) :
    tauq q (z + 2 * m * Real.pi / q) = tauq q z := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h : Complex.I * q * (z + 2 * m * Real.pi / q) = Complex.I * q * z + m * (2 * Real.pi * Complex.I) := by
    field_simp
  simp only [tauq, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `arctan` is analytic at real points. -/
theorem arctan_analytic (t : ℝ) : AnalyticAt ℂ Complex.arctan t := by
  have hden : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hslit : (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    have heq : (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) =
        ((1 - t ^ 2) / (1 + t ^ 2) : ℝ) + ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
      have h1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
      rw [div_eq_iff hden]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [heq, Complex.mem_slitPlane_iff]
    by_cases ht : t = 0
    · left; simp [ht]
    · right
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_zero, zero_add, mul_one]
      rw [add_zero]
      exact div_ne_zero (mul_ne_zero two_ne_zero ht) (by positivity)
  have hA : AnalyticAt ℂ (fun z : ℂ => (1 + z * Complex.I) / (1 - z * Complex.I)) t :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) hden
  exact analyticAt_const.mul (hA.clog hslit)

/-- **The local inverse.** Near a real `x` with `cos(qx/2) ≠ 0`, `g(t) = (2/q)(arctan t + mπ)` inverts `τ_q`. -/
theorem tauq_local_inv {q : ℚ} (hq : q ≠ 0) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (tauq q x) ∧ g (tauq q x) = x ∧
      (∀ᶠ z in 𝓝 (x : ℂ), g (tauq q z) = z) ∧ ∀ᶠ t in 𝓝 (tauq q x), tauq q (g t) = t := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨hτA, hτv, -⟩ := tauq_real q hcos
  set θ₀ : ℝ := q * x / 2 with hθ₀
  set m : ℤ := round (θ₀ / Real.pi) with hm
  have hπ := Real.pi_pos
  -- `θ₀ − mπ ∈ (−π/2, π/2)`
  have hb : |θ₀ - m * Real.pi| < Real.pi / 2 := by
    have h1 : |θ₀ / Real.pi - m| ≤ 1 / 2 := abs_sub_round _
    have h2 : |θ₀ - m * Real.pi| ≤ Real.pi / 2 := by
      have : θ₀ - m * Real.pi = (θ₀ / Real.pi - m) * Real.pi := by field_simp
      rw [this, abs_mul, abs_of_pos hπ]; nlinarith [abs_nonneg (θ₀ / Real.pi - m)]
    refine lt_of_le_of_ne h2 fun h => hcos ?_
    rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 2) |>.1 h with h | h
    · rw [show θ₀ = Real.pi / 2 + m * Real.pi by linarith, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
      ring
    · rw [show θ₀ = -(Real.pi / 2) + m * Real.pi by linarith, Real.cos_add_int_mul_pi, Real.cos_neg,
        Real.cos_pi_div_two]
      ring
  set g : ℂ → ℂ := fun t => 2 / q * (Complex.arctan t + m * Real.pi) with hg
  set t₀ : ℝ := Real.tan θ₀
  have hτx : tauq q x = (t₀ : ℂ) := hτv
  -- `w(z) = qz/2 − mπ` has real part in `(−π/2, π/2)` near `x`
  have hw : ∀ᶠ z in 𝓝 (x : ℂ), -(Real.pi / 2) < ((q : ℂ) * z / 2 - m * Real.pi).re ∧
      ((q : ℂ) * z / 2 - m * Real.pi).re < Real.pi / 2 := by
    have hc : Continuous fun z : ℂ => ((q : ℂ) * z / 2 - m * Real.pi).re :=
      Complex.continuous_re.comp (((continuous_const.mul continuous_id).div_const _).sub continuous_const)
    have hx : ((q : ℂ) * (x : ℂ) / 2 - m * Real.pi).re = θ₀ - m * Real.pi := by
      simp [hθ₀]
    have hab := abs_lt.1 hb
    exact (hc.continuousAt.eventually (Ioo_mem_nhds (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (by show -(Real.pi / 2) < ((q : ℂ) * (x : ℂ) / 2 - m * Real.pi).re; rw [hx]; exact hab.1)
      (by show ((q : ℂ) * (x : ℂ) / 2 - m * Real.pi).re < Real.pi / 2; rw [hx]; exact hab.2))).mono
      fun z hz => hz
  have hcz : ∀ᶠ z in 𝓝 (x : ℂ), Complex.cos (q * z / 2) ≠ 0 := by
    have hc0 : Complex.cos (q * (x : ℂ) / 2) ≠ 0 := by
      rw [show (q : ℂ) * (x : ℂ) / 2 = ((q * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
      exact_mod_cast hcos
    exact ((Complex.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).continuousAt
      (x := (x : ℂ))).eventually_ne hc0
  have hgτ : ∀ᶠ z in 𝓝 (x : ℂ), g (tauq q z) = z := by
    filter_upwards [hw, hcz] with z hwz hcz
    have hcw : Complex.cos ((q : ℂ) * z / 2 - m * Real.pi) ≠ 0 := by
      intro h0; apply hcz
      have hsub := Complex.cos_sub ((q : ℂ) * z / 2) (m * Real.pi)
      rw [Complex.sin_int_mul_pi, mul_zero, add_zero, h0] at hsub
      have hcm : Complex.cos (m * Real.pi) ≠ 0 := by
        intro h; have h2 := Complex.sin_sq_add_cos_sq (m * Real.pi)
        rw [Complex.sin_int_mul_pi, h] at h2; norm_num at h2
      exact (mul_eq_zero.1 hsub.symm).resolve_right hcm
    have h1 : tauq q z = Complex.tan ((q : ℂ) * z / 2 - m * Real.pi) := by
      rw [← tauq_periodic hq (-m) z, tauq_eq_tan]
      · congr 1; push_cast; field_simp; ring
      · rw [show (q : ℂ) * (z + 2 * ((-m : ℤ) : ℂ) * Real.pi / q) / 2 = (q : ℂ) * z / 2 - m * Real.pi by
          push_cast; field_simp; ring]
        exact hcw
    have hne : (q : ℂ) * z / 2 - m * Real.pi ≠ Real.pi / 2 := by
      intro h; have := congrArg Complex.re h; simp only [Complex.div_ofNat_re, Complex.ofReal_re] at this
      linarith [hwz.2]
    rw [hg]
    simp only
    rw [h1, Complex.arctan_tan hne hwz.1 hwz.2.le]
    field_simp
    ring
  -- `cos(arctan t) ≠ 0` and `t ≠ ±i` near `t₀`
  have hatA := arctan_analytic t₀
  have hca : Complex.cos (Complex.arctan t₀) ≠ 0 := by
    rw [← Complex.ofReal_arctan, ← Complex.ofReal_cos]
    exact_mod_cast (Real.cos_arctan_pos t₀).ne'
  have hev1 : ∀ᶠ t in 𝓝 (t₀ : ℂ), Complex.cos (Complex.arctan t) ≠ 0 :=
    (Complex.continuous_cos.continuousAt.comp hatA.continuousAt).eventually_ne hca
  have hev2 : ∀ᶠ t in 𝓝 (t₀ : ℂ), t ≠ Complex.I ∧ t ≠ -Complex.I := by
    have h1 : (t₀ : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; simp at this
    have h2 : (t₀ : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.im h; simp at this
    exact (continuousAt_id.eventually_ne h1).and (continuousAt_id.eventually_ne h2)
  refine ⟨g, ?_, ?_, hgτ, ?_⟩
  · rw [hτx]; exact analyticAt_const.mul (hatA.add analyticAt_const)
  · exact hgτ.self_of_nhds
  · rw [hτx]
    filter_upwards [hev1, hev2] with t h1 h2
    have hgt : g t = 2 / q * Complex.arctan t + 2 * m * Real.pi / q := by rw [hg]; ring
    rw [hgt, tauq_periodic hq m, tauq_eq_tan]
    · rw [show (q : ℂ) * (2 / q * Complex.arctan t) / 2 = Complex.arctan t by field_simp]
      exact Complex.tan_arctan h2.1 h2.2
    · rw [show (q : ℂ) * (2 / q * Complex.arctan t) / 2 = Complex.arctan t by field_simp]
      exact h1

/-! ## Log forms read through `τ_q` -/

/-- A log form's derivative: `V′ + Σ cᵢ·Uᵢ′/Uᵢ`. -/
noncomputable def rhsLF (V : ℂ → ℂ) (T : LTerms) (z : ℂ) : ℂ :=
  deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum

/-- **The pullback of a log form's derivative** near a non-chart real `x`: if `V_x = V_t ∘ τ` and the terms agree
in the same way near `x`, then `rhsLF V_x T_x = (rhsLF V_t T_t ∘ τ)·τ′` on a punctured neighbourhood. -/
theorem rhs_pull {q : ℚ} (hq : q ≠ 0) {x : ℝ} (hcos : Real.cos (q * x / 2) ≠ 0) {Vt Vx : ℂ → ℂ}
    {Tt Tx : LTerms} (hV : MeromorphicAt Vt (tauq q x)) (hT : ∀ cu ∈ Tt, MeromorphicAt cu.2 (tauq q x))
    (hVx : Vx =ᶠ[𝓝 (x : ℂ)] Vt ∘ tauq q)
    (hTx : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 =ᶠ[𝓝 (x : ℂ)] b.2 ∘ tauq q) Tx Tt) :
    rhsLF Vx Tx =ᶠ[𝓝[≠] (x : ℂ)] fun z => rhsLF Vt Tt (tauq q z) * deriv (tauq q) z := by
  classical
  obtain ⟨hτA, -, -⟩ := tauq_real q hcos
  have hτt := tendsto_tauq hq hcos
  have hτn : ∀ᶠ z in 𝓝[≠] (x : ℂ), AnalyticAt ℂ (tauq q) z := nhdsWithin_le_nhds hτA.eventually_analyticAt
  have hVa : ∀ᶠ z in 𝓝[≠] (x : ℂ), AnalyticAt ℂ Vt (tauq q z) := hτt.eventually hV.eventually_analyticAt
  -- the sum, by induction along `Forall₂`
  have hsum : ∀ (Tx Tt : LTerms), (∀ cu ∈ Tt, MeromorphicAt cu.2 (tauq q x)) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 =ᶠ[𝓝 (x : ℂ)] b.2 ∘ tauq q) Tx Tt →
      ∀ᶠ z in 𝓝[≠] (x : ℂ), (Tx.map fun cu => cu.1 * logDeriv cu.2 z).sum =
        (Tt.map fun cu => cu.1 * logDeriv cu.2 (tauq q z)).sum * deriv (tauq q) z := by
    intro Tx Tt hT h
    induction h with
    | nil => exact Eventually.of_forall fun z => by simp
    | @cons a b Tx' Tt' hab _ ih =>
      have hb : MeromorphicAt b.2 (tauq q x) := hT b List.mem_cons_self
      have hba : ∀ᶠ z in 𝓝[≠] (x : ℂ), AnalyticAt ℂ b.2 (tauq q z) := hτt.eventually hb.eventually_analyticAt
      have hd : ∀ᶠ z in 𝓝[≠] (x : ℂ), logDeriv a.2 z = logDeriv (b.2 ∘ tauq q) z := by
        have h1 := hab.2.deriv
        filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hab.2] with z hz1 hz2
        rw [logDeriv_apply, logDeriv_apply, hz1, hz2]
      filter_upwards [ih (fun cu hcu => hT cu (List.mem_cons_of_mem _ hcu)), hba, hτn, hd] with z h1 h2 h3 h4
      rw [List.map_cons, List.sum_cons, h1, List.map_cons, List.sum_cons, h4, hab.1,
        logDeriv_comp h2.differentiableAt h3.differentiableAt]
      ring
  filter_upwards [hsum Tx Tt hT hTx, hVa, hτn, nhdsWithin_le_nhds hVx.deriv] with z h1 h2 h3 h4
  rw [rhsLF, rhsLF, h1, h4, deriv_comp z h2.differentiableAt h3.differentiableAt]
  ring

/-! ## The `t`-level sign (A6e-E′'s `e_along_core`, at one point) -/

theorem sign_at {inp : HypInput} {e : Expr} (hsib : SibHyp inp e) {t : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) {Y : ℂ → ℂ} (hYa : AnalyticAt ℂ Y t)
    (hsq : ∀ᶠ w in 𝓝 (t : ℂ), Y w ^ 2 = lvlFn inp.P w) :
    hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∨
      hypSrcFn inp (fun z => -Y z) =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) := by
  obtain ⟨y, hy2, hysrc⟩ := germ_y_of_sib hsib hcond
  have hYg := GermOf.of_analytic hYa
  have hY2 : GermOf t (lvlFn inp.P) (mk (t : ℂ) Y hYa.meromorphicAt ^ 2) := by
    obtain ⟨hm, h⟩ := hYg.pow 2
    exact ⟨lvlFn_mero _ _, h.trans ((mk_eq_mk _ _ _).2 (hsq.filter_mono nhdsWithin_le_nhds))⟩
  have hsq' := hy2.unique hY2
  have hfac : (y - mk (t : ℂ) Y hYa.meromorphicAt) * (y + mk (t : ℂ) Y hYa.meromorphicAt) = 0 := by
    linear_combination hsq'
  rcases mul_eq_zero.1 hfac with h | h
  · left
    rw [sub_eq_zero] at h
    exact (germ_src hYg inp.src).eventuallyEq (by rw [← h]; exact hysrc)
  · right
    have hy : y = -mk (t : ℂ) Y hYa.meromorphicAt := by linear_combination h
    exact (germ_src hYg.neg inp.src).eventuallyEq (by rw [← hy]; exact hysrc)

end Risch.Analytic.A6d2
