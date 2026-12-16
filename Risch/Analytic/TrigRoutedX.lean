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

/-! ## A family's log form, as a function of `(t, y)` -/

/-- A family's log form `V(t, y)` and terms `(cᵢ, Uᵢ(t, y))`: rational in `(t, y)` (meromorphic compositions),
with the family's identity and `hnz` along every branch `Y` of `y² = P` (A6e's `*_hid`, `*_hnz`). -/
structure FamOK (inp : HypInput) (VΦ : ℂ → ℂ → ℂ) (TΦ : List (ℂ × (ℂ → ℂ → ℂ))) : Prop where
  hVm : ∀ {G H : ℂ → ℂ} {z : ℂ}, MeromorphicAt G z → MeromorphicAt H z →
    MeromorphicAt (fun w => VΦ (G w) (H w)) z
  hTm : ∀ cu ∈ TΦ, ∀ {G H : ℂ → ℂ} {z : ℂ}, MeromorphicAt G z → MeromorphicAt H z →
    MeromorphicAt (fun w => cu.2 (G w) (H w)) z
  hid : ∀ (Y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ Y t → (∀ᶠ w in 𝓝 t, Y w ^ 2 = lvlFn inp.P w) →
    hypSrcFn inp Y =ᶠ[𝓝[≠] t] rhsLF (fun w => VΦ w (Y w)) (TΦ.map fun cu => (cu.1, fun w => cu.2 w (Y w)))
  hnz : ∀ (Y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ Y t → (∀ᶠ w in 𝓝 t, Y w ^ 2 = lvlFn inp.P w) →
    ∀ cu ∈ TΦ, ∃ᶠ w in 𝓝[≠] t, cu.2 w (Y w) ≠ 0

/-- The log form read in `x` along `W`. -/
noncomputable def VxOf (q : ℚ) (P : Lvl 0) (VΦ : ℂ → ℂ → ℂ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  VΦ (tauq q z) (yX q P W z)

noncomputable def TxOf (q : ℚ) (P : Lvl 0) (TΦ : List (ℂ × (ℂ → ℂ → ℂ))) (W : ℂ → ℂ) : LTerms :=
  TΦ.map fun cu => (cu.1, fun z => cu.2 (tauq q z) (yX q P W z))

theorem yX_neg (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) : yX q P (fun z => -W z) = fun z => -yX q P W z := by
  funext z; simp [yX, neg_div]

/-- A meromorphic function frequently nonzero on a punctured neighbourhood is eventually nonzero there. -/
theorem ev_ne_of_freq {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (h : ∃ᶠ w in 𝓝[≠] z, f w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (h0.and_frequently h) (by simp)
  · exact hne

/-- **The non-chart step.** At a real `x` with `cos(qx/2) ≠ 0`, for a branch `W` of the homogenized radicand
near `x`: `e`'s reading is the `x`-level log form's derivative along `W` or along `−W` (punctured), and the
terms along `W` are nonzero on a punctured neighbourhood. -/
theorem nonchart_step (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {inp : HypInput}
    (hsib : SibHyp inp p.et) {VΦ : ℂ → ℂ → ℂ} {TΦ : List (ℂ × (ℂ → ℂ → ℂ))} (hF : FamOK inp VΦ TΦ)
    (hpoly : ∀ z, lvlFn inp.P z = AC1.polyQ (numQ inp.P) z) (hEven : Even (radDeg inp.P)) {x : ℝ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) {W : ℂ → ℂ} (hWa : AnalyticAt ℂ W x)
    (hW2 : ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = homRad p.q (numQ inp.P) z) :
    (cvalL L e =ᶠ[𝓝[≠] (x : ℂ)] rhsLF (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W) ∨
      cvalL L e =ᶠ[𝓝[≠] (x : ℂ)]
        rhsLF (VxOf p.q inp.P VΦ fun z => -W z) (TxOf p.q inp.P TΦ fun z => -W z)) ∧
    ∀ cu ∈ TΦ, ∀ᶠ z in 𝓝[≠] (x : ℂ), cu.2 (tauq p.q z) (yX p.q inp.P W z) ≠ 0 := by
  have hq := toTrig_q_ne_zero hp hk
  obtain ⟨g, hgA, hgx, hgτ, hτg⟩ := tauq_local_inv hq hcos
  obtain ⟨hτA, hτv, -⟩ := tauq_real p.q hcos
  have hτt := tendsto_tauq hq hcos
  set t₀ : ℝ := Real.tan (p.q * x / 2) with ht₀
  set k := radDeg inp.P / 2 with hk2
  have hdk : (numQ inp.P).natDegree = 2 * k := by
    rw [← radDeg_eq, hk2]; exact (Nat.two_mul_div_two_of_even hEven).symm
  have hcx : Complex.cos (p.q * (x : ℂ) / 2) ≠ 0 := by
    rw [show (p.q : ℂ) * (x : ℂ) / 2 = ((p.q * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    exact_mod_cast hcos
  have hcosA : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => Complex.cos (p.q * w / 2)) z := fun z =>
    Complex.analyticAt_cos.comp ((analyticAt_const.mul analyticAt_id).div_const)
  have hgt : Tendsto g (𝓝 (tauq p.q x)) (𝓝 (x : ℂ)) := by
    have := hgA.continuousAt.tendsto; rwa [hgx] at this
  have hcz : ∀ᶠ z in 𝓝 (x : ℂ), Complex.cos (p.q * z / 2) ≠ 0 := (hcosA x).continuousAt.eventually_ne hcx
  -- the `t`-level branch read from a branch `W'` near `x`
  have key : ∀ W' : ℂ → ℂ, AnalyticAt ℂ W' x → (∀ᶠ z in 𝓝 (x : ℂ), W' z ^ 2 = homRad p.q (numQ inp.P) z) →
      AnalyticAt ℂ (fun t => yX p.q inp.P W' (g t)) (tauq p.q x) ∧
      (∀ᶠ t in 𝓝 (tauq p.q x), (yX p.q inp.P W' (g t)) ^ 2 = lvlFn inp.P t) ∧
      (fun z => yX p.q inp.P W' (g (tauq p.q z))) =ᶠ[𝓝 (x : ℂ)] yX p.q inp.P W' := by
    intro W' hWa' hW2'
    have hyA : AnalyticAt ℂ (yX p.q inp.P W') x :=
      hWa'.div ((hcosA x).pow k) (pow_ne_zero _ hcx)
    refine ⟨(show AnalyticAt ℂ (yX p.q inp.P W') (g (tauq p.q x)) by rw [hgx]; exact hyA).comp hgA, ?_, ?_⟩
    · filter_upwards [hgt.eventually hW2', hgt.eventually hcz, hτg] with t h1 h2 h3
      simp only [yX, ← hk2]
      rw [div_pow, h1, homRad_eq _ _ h2, h3, hpoly, hdk, ← pow_mul, mul_comm k 2]
      field_simp
    · filter_upwards [hgτ] with z hz
      rw [hz]
  -- a sign for `W'` gives the identity
  have plus : ∀ W' : ℂ → ℂ, AnalyticAt ℂ W' x → (∀ᶠ z in 𝓝 (x : ℂ), W' z ^ 2 = homRad p.q (numQ inp.P) z) →
      hypSrcFn inp (fun t => yX p.q inp.P W' (g t)) =ᶠ[𝓝[≠] (t₀ : ℂ)] cval (toK p.et) →
      cvalL L e =ᶠ[𝓝[≠] (x : ℂ)] rhsLF (VxOf p.q inp.P VΦ W') (TxOf p.q inp.P TΦ W') := by
    intro W' hWa' hW2' hsgn
    obtain ⟨hYa, hY2, hYτ⟩ := key W' hWa' hW2'
    set Y := fun t => yX p.q inp.P W' (g t) with hY
    have hidt := hF.hid Y _ hYa hY2
    rw [hτv] at hidt
    have hct : ∀ᶠ z in 𝓝[≠] (x : ℂ), cval (toK p.et) (tauq p.q z) =
        rhsLF (fun w => VΦ w (Y w)) (TΦ.map fun cu => (cu.1, fun w => cu.2 w (Y w))) (tauq p.q z) := by
      rw [hτv] at hτt
      exact hτt.eventually (hsgn.symm.trans hidt)
    have hpull := rhs_pull hq hcos (Vt := fun w => VΦ w (Y w))
      (Tt := TΦ.map fun cu => (cu.1, fun w => cu.2 w (Y w))) (Vx := VxOf p.q inp.P VΦ W')
      (Tx := TxOf p.q inp.P TΦ W') (hF.hVm (MeromorphicAt.id _) hYa.meromorphicAt)
      (fun cu hcu => by
        obtain ⟨cu', hcu', rfl⟩ := List.mem_map.1 hcu
        exact hF.hTm cu' hcu' (MeromorphicAt.id _) hYa.meromorphicAt)
      (by filter_upwards [hYτ] with z hz; simp only [VxOf, Function.comp_apply, hY]; rw [hz])
      (by
        refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun cu _ => ?_))
        refine ⟨rfl, ?_⟩
        filter_upwards [hYτ] with z hz
        simp only [Function.comp_apply, hY]; rw [hz])
    filter_upwards [nhdsWithin_le_nhds (trig_pullback_gen e p hp L D hk hcos hcond hbr), hct, hpull]
      with z h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨hYa, hY2, hYτ⟩ := key W hWa hW2
  have hYa' : AnalyticAt ℂ (fun t => yX p.q inp.P W (g t)) (t₀ : ℂ) := by rw [← hτv]; exact hYa
  have hY2' : ∀ᶠ t in 𝓝 (t₀ : ℂ), (yX p.q inp.P W (g t)) ^ 2 = lvlFn inp.P t := by rw [← hτv]; exact hY2
  have hW2n : ∀ᶠ z in 𝓝 (x : ℂ), (fun z => -W z) z ^ 2 = homRad p.q (numQ inp.P) z :=
    hW2.mono fun z hz => by simp only [neg_sq]; exact hz
  refine ⟨?_, fun cu hcu => ?_⟩
  · rcases sign_at hsib hcond hYa' hY2' with h | h
    · exact .inl (plus W hWa hW2 h)
    · refine .inr (plus _ hWa.neg hW2n ?_)
      have : (fun t => yX p.q inp.P (fun z => -W z) (g t)) = fun t => -yX p.q inp.P W (g t) := by
        rw [yX_neg]
      rw [this]; exact h
  · have hm := hF.hTm cu hcu (MeromorphicAt.id (tauq p.q x)) hYa.meromorphicAt
    have hev := ev_ne_of_freq hm (hF.hnz _ _ hYa hY2 cu hcu)
    filter_upwards [hτt.eventually hev, nhdsWithin_le_nhds hYτ] with z h1 h2
    simp only [id] at h1
    rw [h2] at h1
    exact h1

/-! ## Chart points: what holds at points accumulating at `x₀` -/

/-- A property eventually true on a punctured complex neighbourhood of a real `x₀` holds on a whole
neighbourhood of every real `x₁ ≠ x₀` close to `x₀`. -/
theorem near_real {x₀ : ℝ} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), Q z) :
    ∀ᶠ x₁ : ℝ in 𝓝[≠] x₀, ∀ᶠ z in 𝓝 (x₁ : ℂ), Q z := by
  have h1 : ∀ᶠ w in 𝓝 (x₀ : ℂ), ∀ᶠ z in 𝓝 w, z ≠ (x₀ : ℂ) → Q z :=
    eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h)
  have h2 : ∀ᶠ x₁ : ℝ in 𝓝 x₀, ∀ᶠ z in 𝓝 (x₁ : ℂ), z ≠ (x₀ : ℂ) → Q z :=
    Complex.continuous_ofReal.continuousAt.eventually h1
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with x₁ hx₁ hne
  have hne' : (x₁ : ℂ) ≠ (x₀ : ℂ) := by exact_mod_cast hne
  filter_upwards [hx₁, continuousAt_id.eventually_ne hne'] with z h1 h2 using h1 h2

/-- **Fill.** A function meromorphic at a real `x₀` that vanishes near real points accumulating at `x₀` vanishes on a
punctured neighbourhood of `x₀`. -/
theorem fill {f : ℂ → ℂ} {x₀ : ℝ} (hf : MeromorphicAt f x₀)
    (h : ∃ᶠ x₁ : ℝ in 𝓝[≠] x₀, ∀ᶠ z in 𝓝[≠] (x₁ : ℂ), f z = 0) : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h0
  · exfalso
    obtain ⟨x₁, hz, hnz⟩ := (h.and_eventually (near_real hne)).exists
    obtain ⟨z, h1, h2⟩ := (hz.and (nhdsWithin_le_nhds hnz)).exists
    exact h2 h1

/-- **The sign, once on `I`** (A6e-E′'s `e_along_core`, for any two candidates). -/
theorem sign_choice {F₁ F₂ G : ℂ → ℂ} {I : Set ℝ} (hIc : IsPreconnected I)
    (hm : ∀ x ∈ I, MeromorphicAt (fun z => F₁ z - F₂ z) x)
    (hpt : ∀ x ∈ I, G =ᶠ[𝓝[≠] (x : ℂ)] F₁ ∨ G =ᶠ[𝓝[≠] (x : ℂ)] F₂) :
    (∀ x ∈ I, G =ᶠ[𝓝[≠] (x : ℂ)] F₁) ∨ (∀ x ∈ I, G =ᶠ[𝓝[≠] (x : ℂ)] F₂) := by
  classical
  set D : ℂ → ℂ := fun z => F₁ z - F₂ z
  set A := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), G z = F₁ z}
  set B := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), G z = F₂ z}
  set Cz := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), D z = 0}
  set V := {s : ℝ | ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0}
  have hAB : I ⊆ A ∪ B := fun t ht => hpt t ht
  have hCV : I ⊆ Cz ∪ V := fun t ht => (hm t ht).eventually_eq_zero_or_eventually_ne_zero
  have hdisj : Disjoint Cz V := Set.disjoint_left.2 fun s h1 h2 => by
    have h1' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z = 0 := h1
    have h2' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0 := h2
    obtain ⟨z, hz1, hz2⟩ := (h1'.and h2').exists
    exact hz2 hz1
  rcases (I ∩ Cz).eq_empty_or_nonempty with hIC | hIC
  · have hIV : I ⊆ V := fun t ht => ((hCV ht).resolve_left fun h => (Set.eq_empty_iff_forall_notMem.1 hIC) t ⟨ht, h⟩)
    have hd2 : Disjoint (A ∩ V) (B ∩ V) := Set.disjoint_left.2 fun s h1 h2 => by
      have ha' : ∀ᶠ z in 𝓝[≠] (s : ℂ), G z = F₁ z := h1.1
      have hb' : ∀ᶠ z in 𝓝[≠] (s : ℂ), G z = F₂ z := h2.1
      have hv' : ∀ᶠ z in 𝓝[≠] (s : ℂ), D z ≠ 0 := h1.2
      obtain ⟨z, ⟨ha, hb⟩, hv⟩ := ((ha'.and hb').and hv').exists
      exact hv (by simp only [D]; rw [← ha, ← hb, sub_self])
    have hcov : I ⊆ (A ∩ V) ∪ (B ∩ V) := fun t ht => (hAB ht).elim (fun h => Or.inl ⟨h, hIV ht⟩)
      (fun h => Or.inr ⟨h, hIV ht⟩)
    have hoA : IsOpen (A ∩ V) := (isOpen_punct _).inter (isOpen_punct _)
    have hoB : IsOpen (B ∩ V) := (isOpen_punct _).inter (isOpen_punct _)
    rcases (I ∩ (A ∩ V)).eq_empty_or_nonempty with hIA | hIA
    · refine .inr fun t ht => ?_
      rcases hcov ht with h | h
      · exact absurd (Set.mem_inter ht h) (by rw [hIA]; exact Set.notMem_empty _)
      · exact h.1
    · exact .inl fun t ht => (hIc.subset_left_of_subset_union hoA hoB hd2 hcov hIA ht).1
  · have hIC' : I ⊆ Cz := hIc.subset_left_of_subset_union (isOpen_punct _) (isOpen_punct _) hdisj hCV hIC
    refine .inl fun t ht => ?_
    rcases hpt t ht with h | h
    · exact h
    · filter_upwards [hIC' ht, h] with z hz1 hz2
      simp only [D, sub_eq_zero] at hz1
      rw [hz2, hz1]

theorem rhsLF_mero {V : ℂ → ℂ} {T : LTerms} {z : ℂ} (hV : MeromorphicAt V z)
    (hT : ∀ cu ∈ T, MeromorphicAt cu.2 z) : MeromorphicAt (rhsLF V T) z := by
  have hs : ∀ T : LTerms, (∀ cu ∈ T, MeromorphicAt cu.2 z) →
      MeromorphicAt (fun w => (T.map fun cu => cu.1 * logDeriv cu.2 w).sum) z := by
    intro T hT
    induction T with
    | nil => simp
    | cons a T ih =>
      have ha := hT a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      exact ((MeromorphicAt.const _ z).mul (ha.deriv.div ha)).add
        (ih fun cu hcu => hT cu (List.mem_cons_of_mem _ hcu))
  exact hV.deriv.add (hs T hT)

/-! ## The common proof of A6d-2b -/

/-- **The common proof of A6d-2b.** For a family `(VΦ, TΦ)` with `FamOK`, a polynomial radicand of even positive
degree, and the sibling bridge `hsib` for `e_t`: on an open preconnected `I` (chart points allowed), a branch
`W` of the homogenized radicand along `I` (`HypAlongX`) and A6e-C's conclusion for `e` on `I` with the
family's log form read in `x` along `W`. -/
theorem formBX_gen (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {inp : HypInput}
    (hsib : SibHyp inp p.et) {VΦ : ℂ → ℂ → ℂ} {TΦ : List (ℂ × (ℂ → ℂ → ℂ))} (hF : FamOK inp VΦ TΦ)
    (hpoly : isPoly inp.P = true) (hdeg : 0 < radDeg inp.P) (hEven : Even (radDeg inp.P)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn inp.P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ W : ℂ → ℂ, HypAlongX p.q inp.P I W ∧
      FormB I (cvalL L e) (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W) := by
  classical
  have hgA : ∀ x ∈ I, AnalyticAt ℂ (cvalL L e) x := fun x hx => by
    obtain ⟨-, hF, -⟩ := kbridge x L (D x) e (hk x hx).hL (hk x hx).hnz (hk x hx).hexp (hk x hx).hlogA
    exact hF
  rcases I.eq_empty_or_nonempty with hIe | ⟨x₁, hx₁⟩
  · subst hIe
    exact ⟨0, fun x hx => absurd hx (Set.notMem_empty x), logForm_along hIo hIc
      (fun x hx => absurd hx (Set.notMem_empty x)) (fun x hx => absurd hx (Set.notMem_empty x))
      (fun _ _ x hx => absurd hx (Set.notMem_empty x)) (fun x hx => absurd hx (Set.notMem_empty x))⟩
  have hq := toTrig_q_ne_zero hp (hk x₁ hx₁)
  have hlvl := lvlFn_isPoly hpoly
  have hN0 : numQ inp.P ≠ 0 := by
    intro h; rw [radDeg_eq, h, Polynomial.natDegree_zero] at hdeg; exact absurd hdeg (lt_irrefl 0)
  have hEvenN : Even (numQ inp.P).natDegree := by rw [← radDeg_eq]; exact hEven
  have hcC : ∀ x : ℝ, Real.cos (p.q * x / 2) ≠ 0 → Complex.cos (p.q * (x : ℂ) / 2) ≠ 0 := fun x hc => by
    rw [show (p.q : ℂ) * (x : ℂ) / 2 = ((p.q * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    exact_mod_cast hc
  have hcC0 : ∀ x : ℝ, Real.cos (p.q * x / 2) = 0 → Complex.cos (p.q * (x : ℂ) / 2) = 0 := fun x hc => by
    rw [show (p.q : ℂ) * (x : ℂ) / 2 = ((p.q * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, hc]
    simp
  -- the homogenized radicand is analytic and nonzero on `I`
  have hFI : ∀ x ∈ I, AnalyticAt ℂ (homRad p.q (numQ inp.P)) x ∧ homRad p.q (numQ inp.P) x ≠ 0 := by
    intro x hx
    refine ⟨homRad_analytic _ _ _, ?_⟩
    by_cases hc : Real.cos (p.q * x / 2) = 0
    · rw [homRad_chart _ _ hEvenN (hcC0 x hc)]
      exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 hN0
    · rw [homRad_eq _ _ (hcC x hc), ← hlvl, (tauq_real p.q hc).2.1]
      exact mul_ne_zero (pow_ne_zero _ (hcC x hc)) (hP x hx hc)
  obtain ⟨W₀, hW₀⟩ := branch_exists_gen hIc hFI (homRad_real p.q (numQ inp.P))
  have hW₀n : ∀ x ∈ I, AnalyticAt ℂ (fun z => -W₀ z) x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), (fun z => -W₀ z) z ^ 2 = homRad p.q (numQ inp.P) z := fun x hx =>
    ⟨(hW₀ x hx).1.neg, (hW₀ x hx).2.mono fun z hz => by simp only [neg_sq]; exact hz⟩
  have hcosA : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => Complex.cos (p.q * w / 2)) z := fun z =>
    Complex.analyticAt_cos.comp ((analyticAt_const.mul analyticAt_id).div_const)
  -- a branch: `HypAlongX`, meromorphy, `hnz`
  have halong : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = homRad p.q (numQ inp.P) z) → HypAlongX p.q inp.P I W := by
    intro W hW x hx
    refine ⟨(hW x hx).1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hW x hx).2, cos_ne_punct hq x] with z h1 h2
    rw [h1, homRad_eq _ _ h2, hlvl, radDeg_eq]
  have hyXm : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x) → ∀ x ∈ I, MeromorphicAt (yX p.q inp.P W) x :=
    fun W hW x hx => (hW x hx).meromorphicAt.div ((hcosA x).meromorphicAt.pow _)
  have hVm : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x) → ∀ x ∈ I, MeromorphicAt (VxOf p.q inp.P VΦ W) x :=
    fun W hW x hx => hF.hVm (tauq_mero _ _) (hyXm W hW x hx)
  have hTm : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x) → ∀ cu ∈ TxOf p.q inp.P TΦ W, ∀ x ∈ I,
      MeromorphicAt cu.2 x := fun W hW cu hcu x hx => by
    obtain ⟨cu', hcu', rfl⟩ := List.mem_map.1 hcu
    exact hF.hTm cu' hcu' (tauq_mero _ _) (hyXm W hW x hx)
  have hRm : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x) → ∀ x ∈ I,
      MeromorphicAt (rhsLF (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W)) x :=
    fun W hW x hx => rhsLF_mero (hVm W hW x hx) fun cu hcu => hTm W hW cu hcu x hx
  have hnear : ∀ x₀ ∈ I, ∀ᶠ x : ℝ in 𝓝[≠] x₀, x ∈ I ∧ Real.cos (p.q * x / 2) ≠ 0 := by
    intro x₀ hx₀
    have h1 : ∀ᶠ x : ℝ in 𝓝[≠] x₀, x ∈ I := nhdsWithin_le_nhds (hIo.mem_nhds hx₀)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] x₀, Complex.cos (p.q * (x : ℂ) / 2) ≠ 0 :=
      A6c.ev_real_punct (cos_ne_punct hq x₀)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, fun h => hx2 (hcC0 x h)⟩
  have hns : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = homRad p.q (numQ inp.P) z) → ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → _ :=
    fun W hW x hx hc => nonchart_step e p hp hsib hF hlvl hEven L (D x) (hk x hx) hc (hcond x hx hc)
      (hbr x hx) (hW x hx).1 (hW x hx).2
  have hU : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = homRad p.q (numQ inp.P) z) → ∀ cu ∈ TxOf p.q inp.P TΦ W, ∀ x ∈ I,
      MeromorphicAt cu.2 x ∧ meromorphicOrderAt cu.2 x ≠ ⊤ := by
    intro W hW cu hcu x hx
    have hm := hTm W (fun y hy => (hW y hy).1) cu hcu x hx
    obtain ⟨cu', hcu', rfl⟩ := List.mem_map.1 hcu
    have hns' : ∀ y ∈ I, Real.cos (p.q * y / 2) ≠ 0 →
        ∀ᶠ z in 𝓝[≠] (y : ℂ), cu'.2 (tauq p.q z) (yX p.q inp.P W z) ≠ 0 :=
      fun y hy hc => (hns W hW y hy hc).2 cu' hcu'
    refine ⟨hm, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).2 ?_⟩
    by_cases hc : Real.cos (p.q * x / 2) = 0
    · rcases hm.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso
        obtain ⟨y, hy, hz⟩ := ((hnear x hx).and (near_real h0)).exists
        obtain ⟨z, h1, h2⟩ := ((hns' y hy.1 hy.2).and (nhdsWithin_le_nhds hz)).exists
        exact h1 h2
      · exact hne
    · exact hns' x hx hc
  -- at each point, `W₀` or `−W₀`
  have hpt : ∀ x ∈ I, cvalL L e =ᶠ[𝓝[≠] (x : ℂ)] rhsLF (VxOf p.q inp.P VΦ W₀) (TxOf p.q inp.P TΦ W₀) ∨
      cvalL L e =ᶠ[𝓝[≠] (x : ℂ)]
        rhsLF (VxOf p.q inp.P VΦ fun z => -W₀ z) (TxOf p.q inp.P TΦ fun z => -W₀ z) := by
    intro x hx
    by_cases hc : Real.cos (p.q * x / 2) = 0
    · have hfr := ((hnear x hx).mono fun y hy => (hns W₀ hW₀ y hy.1 hy.2).1).frequently
      have hfill : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x) →
          (∃ᶠ y : ℝ in 𝓝[≠] x, cvalL L e =ᶠ[𝓝[≠] (y : ℂ)]
            rhsLF (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W)) →
          cvalL L e =ᶠ[𝓝[≠] (x : ℂ)] rhsLF (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W) := by
        intro W hWa h
        have hm : MeromorphicAt (fun z => cvalL L e z - rhsLF (VxOf p.q inp.P VΦ W)
            (TxOf p.q inp.P TΦ W) z) x := (hgA x hx).meromorphicAt.sub (hRm W hWa x hx)
        exact (fill hm (h.mono fun y hy => hy.mono fun z hz => by rw [hz, sub_self])).mono
          fun z hz => sub_eq_zero.1 hz
      rcases Filter.frequently_or_distrib.1 hfr with h | h
      · exact .inl (hfill W₀ (fun y hy => (hW₀ y hy).1) h)
      · exact .inr (hfill _ (fun y hy => (hW₀n y hy).1) h)
    · exact (hns W₀ hW₀ x hx hc).1
  have hDm : ∀ x ∈ I, MeromorphicAt (fun z => rhsLF (VxOf p.q inp.P VΦ W₀) (TxOf p.q inp.P TΦ W₀) z -
      rhsLF (VxOf p.q inp.P VΦ fun z => -W₀ z) (TxOf p.q inp.P TΦ fun z => -W₀ z) z) x := fun x hx =>
    (hRm W₀ (fun y hy => (hW₀ y hy).1) x hx).sub (hRm _ (fun y hy => (hW₀n y hy).1) x hx)
  have fin : ∀ W : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = homRad p.q (numQ inp.P) z) →
      (∀ x ∈ I, cvalL L e =ᶠ[𝓝[≠] (x : ℂ)] rhsLF (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W)) →
      ∃ W : ℂ → ℂ, HypAlongX p.q inp.P I W ∧
        FormB I (cvalL L e) (VxOf p.q inp.P VΦ W) (TxOf p.q inp.P TΦ W) := fun W hW hid =>
    ⟨W, halong W hW, logForm_along hIo hIc hgA (hVm W fun y hy => (hW y hy).1) (hU W hW) hid⟩
  rcases sign_choice hIc hDm hpt with h | h
  · exact fin W₀ hW₀ h
  · exact fin _ hW₀n h

end Risch.Analytic.A6d2
