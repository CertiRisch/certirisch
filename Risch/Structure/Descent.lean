import Risch.Structure.Check
import Risch.Monomial.Liouville
import Risch.Exp.Spec.OracleNo
import Risch.Exp.Spec.OracleAB

/-!
# The descent stages for S1 (ADR 0006, the 9.3.1 timebox; signed off 2026-11-06)

The three stage statements of Appendix C, unchanged: `exp_step_descent` (T0),
`log_step_descent` (T1) and `combQ_snoc_theta` (T2). Proofs are added stage by stage.
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

namespace Risch

/-! ## Descent stages for S1 (the 9.3.1 timebox, T0–T2; v5, for sign-off before T0)

S1 is proved by induction on the top step. Each stage statement takes S1's hypothesis
`N·Dv = Du/u` at level `n+1`, over a regular `T.snoc s`, and returns the form of `v` (and of `u`
when `u ≠ 0`) one level down, with a descended equation in S1's own shape, so that the induction
hypothesis applies to it directly. -/

/-- **T0: the exp step** (open risk 3). Over a regular `T.snoc (exp b)`: `v` lies in the level
below, `u` is `w·tᵉ` up to the lift, and `v₀ − (e/N)·b` satisfies S1's hypothesis one level down
**with the same `N`** and `u₀ = w`. In S1's induction, `r_n = −e/N`.

Both hypotheses are needed: with `N = 0`, `v = t` on `ℚ(x)(eˣ)` satisfies `0·Dv = D1/1` but
`t ∉ up(ℚ(x))`; over the irregular `exp 0` (`t′ = 0`), `v = t`, `N = 1`, `u = 1` satisfies it too,
with the same failure. -/
theorem exp_step_descent {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.exp b)).D v = (T.snoc (.exp b)).D u / u) :
    ∃ (v₀ w : Lvl n) (e : ℤ), v = Lvl.up v₀ ∧ w ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up w * Lvl.t n ^ e) ∧
      (N : Lvl n) * T.D (v₀ - (((e : ℚ) / N : ℚ) : Lvl n) * b) = T.D w / w := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have ht0 : Lvl.t n ≠ 0 := Lvl.t_ne_zero n
  have hNn : (N : Lvl n) ≠ 0 := Int.cast_ne_zero.mpr hN
  -- the model `Lvl n (t)` with `t′ = b′·t`, and no new constants in it
  have hnc := Exp.OracleSpec.hnc_of_regular T (.exp b) hreg
    (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X) (fun _ => rfl)
  rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
    CompPoly.CPolynomial.X_toPoly] at hnc
  have hD : ∀ f : Lvl (n + 1), Frac.toRF ((T.snoc (.exp b)).D f) =
      monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D b) * Polynomial.X)) (Frac.toRF f) := by
    intro f
    have e : algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D b) * Polynomial.X) = RatFunc.C (T.D b) * RatFunc.X := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X]
    exact Frac.toRF_derivation _ f
  -- 1. `v` lies in the level below (T8, tracked)
  have hm : (N : RatFunc (Lvl n)) * monomialDerivation (algebraMap (Polynomial (Lvl n))
        (RatFunc (Lvl n)) (Polynomial.C (T.D b) * Polynomial.X)) (Frac.toRF v) =
      monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D b) * Polynomial.X)) (Frac.toRF u) / Frac.toRF u := by
    rw [← hD, ← hD]
    have h1 : Frac.toRFHom ((N : Frac (Lvl n)) * ofL ((T.snoc (.exp b)).D v)) =
        Frac.toRFHom (ofL ((T.snoc (.exp b)).D u) / ofL u) :=
      congrArg (Frac.toRFHom (K := Lvl n)) h
    rw [map_mul, map_div₀, map_intCast] at h1
    exact h1
  have hNr : (N : RatFunc (Lvl n)) ≠ 0 := Int.cast_ne_zero.mpr hN
  obtain ⟨a, ha⟩ := mem_range_of_liouville_eq_exp hnc 0 (ι := Unit)
    (fun _ => ((N : Lvl n))⁻¹) (fun _ => Frac.toRF u) (-Frac.toRF v) (by
      rw [Fintype.sum_unique, map_zero, map_neg, map_inv₀, map_intCast, ← hm]
      field_simp
      ring)
  have hv : v = Lvl.up (-a) := Frac.toRF_injective (by
    change Frac.toRF v = Frac.toRF (Frac.C (-a))
    rw [Frac.toRF_C, ← RatFunc.algebraMap_eq_C, map_neg, ha, neg_neg])
  have hDv : (T.snoc (.exp b)).D v = Lvl.up (T.D (-a)) := by rw [hv, Tower.D_up]
  rw [hDv] at h
  by_cases hu : u = 0
  · -- `u = 0`: then `Du/u = 0`, so `v₀` is a constant; `w = 1`, `e = 0`
    refine ⟨-a, 1, 0, hv, one_ne_zero, fun h0 => absurd hu h0, ?_⟩
    rw [hu, div_zero] at h
    have h0 : (N : Lvl n) * T.D (-a) = 0 := by
      apply Lvl.up_injective
      rw [map_mul, map_intCast, h, map_zero]
    simp only [Int.cast_zero, Rat.cast_zero, zero_div, zero_mul, sub_zero,
      Derivation.map_one_eq_zero, div_one]
    exact h0
  · -- 2. `u′/u ∈ k` is `e·b′ + c′/c` (the polynomial part of a log-derivative)
    obtain ⟨c, e, hc, hr⟩ := Exp.OracleSpec.polyLogDeriv_exp (K := Lvl n) (T.D b)
      (w := (u : Frac (Lvl n))) hu (r := CompPoly.CPolynomial.C ((N : Lvl n) * T.D (-a))) (by
        rw [Exp.OracleSpec.ofP_C']
        show Lvl.up ((N : Lvl n) * T.D (-a)) = (T.snoc (.exp b)).D u / u
        rw [map_mul, map_intCast]
        exact h)
    have heq : (N : Lvl n) * T.D (-a) = (e : Lvl n) * T.D b + T.D c / c := by
      have h2 := congrArg CompPoly.CPolynomial.toPoly hr
      rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly] at h2
      exact Polynomial.C_injective h2
    -- 3. `u / (c·tᵉ)` is a constant, hence rational: `u = q·c·tᵉ`
    have hc' : Lvl.up c ≠ 0 := (map_ne_zero _).mpr hc
    have hte : Lvl.t n ^ e ≠ 0 := zpow_ne_zero _ ht0
    have hDt : (T.snoc (.exp b)).D (Lvl.t n ^ e) = (e : Lvl (n + 1)) * Lvl.up (T.D b) *
        Lvl.t n ^ e := by
      rw [Derivation.leibniz_zpow, Tower.D_exp_t, zpow_sub_one₀ ht0, zsmul_eq_mul, smul_eq_mul]
      field_simp
    have hDu : (T.snoc (.exp b)).D u = u * Lvl.up ((e : Lvl n) * T.D b + T.D c / c) := by
      rw [← heq, map_mul, map_intCast, h]
      field_simp
    have hy : (T.snoc (.exp b)).D (u / (Lvl.up c * Lvl.t n ^ e)) = 0 := by
      rw [Derivation.leibniz_div, Derivation.leibniz, hDt, hDu, Tower.D_up, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_intCast, map_div₀]
      field_simp
      ring
    obtain ⟨q, hq⟩ := hreg _ hy
    have hq0 : (q : Lvl n) ≠ 0 := by
      intro h0
      apply hu
      have : u / (Lvl.up c * Lvl.t n ^ e) = 0 := by
        rw [hq, ← map_ratCast Lvl.up, h0, map_zero]
      rwa [div_eq_zero_iff, or_iff_left (mul_ne_zero hc' hte)] at this
    refine ⟨-a, (q : Lvl n) * c, e, hv, mul_ne_zero hq0 hc, fun _ => ?_, ?_⟩
    · rw [map_mul, map_ratCast, ← hq]
      field_simp
    · have hDq : T.D (q : Lvl n) = 0 := Run.deriv_ratCast (L := Lvl n) q
      have hDr : T.D ((((e : ℚ) / N : ℚ)) : Lvl n) = 0 := Run.deriv_ratCast (L := Lvl n) _
      have hw : T.D ((q : Lvl n) * c) / ((q : Lvl n) * c) = T.D c / c := by
        rw [Derivation.leibniz, hDq, smul_zero, add_zero, smul_eq_mul]
        field_simp
      rw [hw, Derivation.map_sub, Derivation.leibniz, hDr, smul_zero, add_zero, smul_eq_mul,
        mul_sub, heq]
      push_cast
      field_simp
      ring

/-- **T1: the log step, tracked** (open risk 1). Over a regular `T.snoc (log u0)`: `v = c·t + v₀`
with `c ∈ ℚ`, `u` lies in the level below, and `v₀` satisfies S1's hypothesis one level down
**with `N` multiplied by `c`'s denominator** (`M = c.den·N`) and `u₀ = u₁^{c.den}·u0^{−N·c.num}`.
In S1's induction, `r_n = −c`.

Both hypotheses are needed: with `N = 0`, `v = t²` on `ℚ(x)(log x)` satisfies `0·Dv = D1/1` but is
not `c·t + v₀`; over the irregular `log 1` (`t′ = 0`), `v = t²`, `N = 1`, `u = 1` satisfies it
too, with the same failure. -/
theorem log_step_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.log u0 hu0)).D v = (T.snoc (.log u0 hu0)).D u / u) :
    ∃ (c : ℚ) (v₀ u₁ : Lvl n), v = (c : Lvl (n + 1)) * Lvl.t n + Lvl.up v₀ ∧ u₁ ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up u₁) ∧
      ((((c.den : ℤ) * N : ℤ)) : Lvl n) * T.D v₀ =
        T.D (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) /
          (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hT : IsRegularTower T := IsRegularTower.of_snoc hreg
  have hNn : (N : Lvl n) ≠ 0 := Int.cast_ne_zero.mpr hN
  -- the model `Lvl n (t)` with `t′ = u0′/u0`, and no new constants in it
  have hnc := Exp.OracleSpec.hnc_of_regular T (.log u0 hu0) hreg
    (CompPoly.CPolynomial.C (T.D u0 / u0)) (fun _ => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  have hD : ∀ f : Lvl (n + 1), Frac.toRF ((T.snoc (.log u0 hu0)).D f) =
      monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D u0 / u0))) (Frac.toRF f) := by
    intro f
    show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C (T.D u0 / u0)) (ofL f)) = _
    rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF_C]
    rfl
  -- 1. `v = c₁·t + c₀` with `c₁′ = 0` (T7, tracked)
  have hm : (N : RatFunc (Lvl n)) * monomialDerivation (algebraMap (Polynomial (Lvl n))
        (RatFunc (Lvl n)) (Polynomial.C (T.D u0 / u0))) (Frac.toRF v) =
      monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D u0 / u0))) (Frac.toRF u) / Frac.toRF u := by
    rw [← hD, ← hD]
    have h1 : Frac.toRFHom ((N : Frac (Lvl n)) * ofL ((T.snoc (.log u0 hu0)).D v)) =
        Frac.toRFHom (ofL ((T.snoc (.log u0 hu0)).D u) / ofL u) :=
      congrArg (Frac.toRFHom (K := Lvl n)) h
    rw [map_mul, map_div₀, map_intCast] at h1
    exact h1
  have hNr : (N : RatFunc (Lvl n)) ≠ 0 := Int.cast_ne_zero.mpr hN
  obtain ⟨c₁, c₀, hc1, hv⟩ := exists_eq_mul_X_add_of_liouville_eq_log hnc 0 (ι := Unit)
    (fun _ => ((N : Lvl n))⁻¹) (fun _ => Frac.toRF u) (-Frac.toRF v) (by
      rw [Fintype.sum_unique, map_zero, map_neg, map_inv₀, map_intCast, ← hm]
      field_simp
      ring)
  -- `c₁` is a constant of the regular level below, so it is rational
  obtain ⟨r, hr⟩ := hT c₁ hc1
  have hv' : Frac.toRF (ofL v) = -(algebraMap (Lvl n) (RatFunc (Lvl n)) c₁ * RatFunc.X +
      algebraMap (Lvl n) (RatFunc (Lvl n)) c₀) := by
    rw [← hv, neg_neg]; rfl
  have key : Frac.toRFHom (ofL v) =
      Frac.toRFHom ((((-r : ℚ)) : Frac (Lvl n)) * Frac.X + Frac.C (-c₀)) := by
    rw [map_add, map_mul, map_ratCast, Frac.toRFHom_apply, Frac.toRFHom_apply,
      Frac.toRFHom_apply, Frac.toRF_X, Frac.toRF_C, hv', hr, map_ratCast, map_neg,
      RatFunc.algebraMap_eq_C]
    push_cast
    ring
  have hvf : v = (((-r : ℚ)) : Lvl (n + 1)) * Lvl.t n + Lvl.up (-c₀) :=
    Frac.toRFHom_injective key
  have hDc : (T.snoc (.log u0 hu0)).D (((-r : ℚ)) : Lvl (n + 1)) = 0 := by
    let _ : Differential (Lvl (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩
    exact Run.deriv_ratCast _
  have hDv : (T.snoc (.log u0 hu0)).D v =
      Lvl.up ((((-r : ℚ)) : Lvl n) * (T.D u0 / u0) + T.D (-c₀)) := by
    rw [hvf, Derivation.map_add, Derivation.leibniz, hDc, Tower.D_log_t, Tower.D_up, smul_zero,
      add_zero, smul_eq_mul, map_add, map_mul, map_ratCast]
  rw [hDv] at h
  -- 2. `u` lies in the level below: `u = up u₁` with `N·(c·a + v₀′) = u₁′/u₁`
  obtain ⟨u₁, hu₁, hu₁u, hstar⟩ : ∃ u₁ : Lvl n, u₁ ≠ 0 ∧ (u ≠ 0 → u = Lvl.up u₁) ∧
      (N : Lvl n) * ((((-r : ℚ)) : Lvl n) * (T.D u0 / u0) + T.D (-c₀)) = T.D u₁ / u₁ := by
    by_cases hu : u = 0
    · refine ⟨1, one_ne_zero, fun h0 => absurd hu h0, ?_⟩
      rw [hu, div_zero] at h
      rw [Derivation.map_one_eq_zero, zero_div]
      apply Lvl.up_injective
      rw [map_mul, map_intCast, h, map_zero]
    · obtain ⟨c', hc', hr'⟩ := Exp.OracleSpec.polyLogDeriv_prim (K := Lvl n) (T.D u0 / u0)
        (w := (u : Frac (Lvl n))) hu
        (r := CompPoly.CPolynomial.C ((N : Lvl n) * ((((-r : ℚ)) : Lvl n) * (T.D u0 / u0) +
          T.D (-c₀)))) (by
          rw [Exp.OracleSpec.ofP_C']
          show Lvl.up ((N : Lvl n) * ((((-r : ℚ)) : Lvl n) * (T.D u0 / u0) + T.D (-c₀))) =
            (T.snoc (.log u0 hu0)).D u / u
          rw [map_mul, map_intCast]
          exact h)
      have heq : (N : Lvl n) * ((((-r : ℚ)) : Lvl n) * (T.D u0 / u0) + T.D (-c₀)) =
          T.D c' / c' := by
        have h2 := congrArg CompPoly.CPolynomial.toPoly hr'
        rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly] at h2
        exact Polynomial.C_injective h2
      -- `u / c'` is a constant, hence rational
      have hc'' : Lvl.up c' ≠ 0 := (map_ne_zero _).mpr hc'
      have hDu : (T.snoc (.log u0 hu0)).D u = u * Lvl.up (T.D c' / c') := by
        rw [← heq, map_mul, map_intCast, h]
        field_simp
      have hy : (T.snoc (.log u0 hu0)).D (u / Lvl.up c') = 0 := by
        rw [Derivation.leibniz_div, hDu, Tower.D_up, smul_eq_mul, smul_eq_mul, map_div₀]
        field_simp
        ring
      obtain ⟨q, hq⟩ := hreg _ hy
      have hq0 : (q : Lvl n) ≠ 0 := by
        intro h0
        apply hu
        have : u / Lvl.up c' = 0 := by rw [hq, ← map_ratCast Lvl.up, h0, map_zero]
        rwa [div_eq_zero_iff, or_iff_left hc''] at this
      have hDq : T.D (q : Lvl n) = 0 := Run.deriv_ratCast (L := Lvl n) q
      refine ⟨(q : Lvl n) * c', mul_ne_zero hq0 hc', fun _ => ?_, ?_⟩
      · rw [map_mul, map_ratCast, ← hq]
        field_simp
      · rw [heq, Derivation.leibniz, hDq, smul_zero, add_zero, smul_eq_mul]
        field_simp
  -- 3. clear `c`'s denominator
  refine ⟨-r, -c₀, u₁, hvf, hu₁, hu₁u, ?_⟩
  have hlz : ∀ (x : Lvl n) (m : ℤ), x ≠ 0 → T.D (x ^ m) / x ^ m = (m : Lvl n) * (T.D x / x) := by
    intro x m hx
    rw [Derivation.leibniz_zpow, zpow_sub_one₀ hx, zsmul_eq_mul, smul_eq_mul]
    field_simp
  have hA : u₁ ^ ((-r).den : ℤ) ≠ 0 := zpow_ne_zero _ hu₁
  have hB : u0 ^ (-(N * (-r).num)) ≠ 0 := zpow_ne_zero _ hu0
  have hcn : (((-r : ℚ)) : Lvl n) * ((-r).den : Lvl n) = ((-r).num : Lvl n) := by
    rw [Rat.cast_def]
    field_simp
  have hprod : ∀ x y : Lvl n, x ≠ 0 → y ≠ 0 → T.D (x * y) / (x * y) = T.D x / x + T.D y / y := by
    intro x y hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hprod _ _ hA hB, hlz _ _ hu₁, hlz _ _ hu0]
  push_cast
  linear_combination ((-r).den : Lvl n) * hstar - (N : Lvl n) * (T.D u0 / u0) * hcn

/-- **T2: the θ bookkeeping** (open risk 2). The top sum splits into the lifted sum below and the
top step's term; `(T.snoc s).theta (Fin.last n)` is `t` for a log step and `up b` for an exp step
(by definition). -/
theorem combQ_snoc_theta {n : ℕ} (T : Tower n) (s : Step n) (r : Fin n → ℚ) (c : ℚ) :
    combQ (Fin.snoc r c : Fin (n + 1) → ℚ) (T.snoc s).theta =
      Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) := by
  have hcs : ∀ i : Fin n, (T.snoc s).theta i.castSucc = Lvl.up (T.theta i) := by
    intro i
    cases s <;> simp only [Tower.theta, Fin.lastCases_castSucc]
  unfold combQ
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, map_sum]
  simp only [Fin.snoc_castSucc, hcs, map_mul, map_ratCast]

/-- The top `θ` of a log step is `t`. -/
@[simp] theorem Tower.theta_last_log {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) :
    (T.snoc (.log u hu)).theta (Fin.last n) = Lvl.t n := by
  simp only [Tower.theta, Fin.lastCases_last]

/-- The top `θ` of an exp step `exp b` is `b`. -/
@[simp] theorem Tower.theta_last_exp {n : ℕ} (T : Tower n) (b : Lvl n) :
    (T.snoc (.exp b)).theta (Fin.last n) = Lvl.up b := by
  simp only [Tower.theta, Fin.lastCases_last]

/-- **T3, the base `ℚ(x)`** (descent review L-2): if `N·Dv = Du/u` in `ℚ(x)` with `N ≠ 0`, then
`v ∈ ℚ`. The tracked T7 with `a = 1` (`x′ = 1`, constants `ℚ`) gives `v = c₁·x + c₀`; then
`Du/u = N·c₁` is a constant logarithmic derivative, which in `ℚ(x)` is `0` (`polyLogDeriv_prim`
over `ℚ`, whose derivation is zero), so `c₁ = 0`. -/
theorem base_descent (N : ℤ) (hN : N ≠ 0) (v u : Lvl 0)
    (h : (N : Lvl 0) * (Tower.base : Tower 0).D v = (Tower.base : Tower 0).D u / u) :
    ∃ q : ℚ, v = (q : Lvl 0) := by
  let _ : Differential ℚ := ⟨0⟩
  have hd0 : ∀ a : ℚ, a′ = 0 := fun _ => rfl
  have hnc : ModelNoNewConstants (Polynomial.C (1 : ℚ)) :=
    modelNoNewConstants_of_primitive (1 : ℚ) (fun w hw => zero_ne_one ((hd0 w).symm.trans hw))
  have hD : ∀ f : Lvl 0, Frac.toRF ((Tower.base : Tower 0).D f) =
      monomialDerivation (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C 1))
        (Frac.toRF f) := by
    intro f
    rw [monomialDerivation_apply, RatFunc.algebraMap_C, ← Frac.tpRF_C]
    exact Frac.toRF_derivation _ (ofL0 f)
  have hm : (N : RatFunc ℚ) * monomialDerivation (algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (Polynomial.C 1)) (Frac.toRF v) =
      monomialDerivation (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C 1))
        (Frac.toRF u) / Frac.toRF u := by
    rw [← hD, ← hD]
    have h1 : Frac.toRFHom ((N : Frac ℚ) * ofL0 ((Tower.base : Tower 0).D v)) =
        Frac.toRFHom (ofL0 ((Tower.base : Tower 0).D u) / ofL0 u) :=
      congrArg (Frac.toRFHom (K := ℚ)) h
    rw [map_mul, map_div₀, map_intCast] at h1
    exact h1
  have hNr : (N : RatFunc ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  obtain ⟨c₁, c₀, -, hv⟩ := exists_eq_mul_X_add_of_liouville_eq_log hnc 0 (ι := Unit)
    (fun _ => ((N : ℚ))⁻¹) (fun _ => Frac.toRF u) (-Frac.toRF v) (by
      rw [Fintype.sum_unique, map_zero, map_neg, map_inv₀, map_intCast, ← hm]
      field_simp
      ring)
  have hv' := neg_eq_iff_eq_neg.mp hv
  have key : Frac.toRFHom (ofL0 v) =
      Frac.toRFHom ((((-c₁ : ℚ)) : Frac ℚ) * Frac.X + (((-c₀ : ℚ)) : Frac ℚ)) := by
    rw [map_add, map_mul, map_ratCast, map_ratCast, Frac.toRFHom_apply, Frac.toRFHom_apply,
      Frac.toRF_X]
    rw [show Frac.toRF (ofL0 v) = Frac.toRF v from rfl, hv', RatFunc.algebraMap_eq_C,
      eq_ratCast RatFunc.C c₁, eq_ratCast RatFunc.C c₀]
    push_cast
    ring
  have hvf : v = (((-c₁ : ℚ)) : Lvl 0) * Lvl.x 0 + (((-c₀ : ℚ)) : Lvl 0) :=
    Frac.toRFHom_injective key
  have hDr : ∀ a : ℚ, (Tower.base : Tower 0).D ((a : ℚ) : Lvl 0) = 0 := fun a => by
    let _ : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    exact Run.deriv_ratCast _
  have hDv : (Tower.base : Tower 0).D v = (((-c₁ : ℚ)) : Lvl 0) := by
    rw [hvf, Derivation.map_add, Derivation.leibniz, hDr, hDr, smul_zero, add_zero, add_zero,
      smul_eq_mul, Tower.D_base_x, mul_one]
  rw [hDv] at h
  -- `Du/u = N·(−c₁)` is a constant; it must be `0`
  have hc0 : (N : ℚ) * -c₁ = 0 := by
    by_cases hu : u = 0
    · rw [hu, div_zero] at h
      exact_mod_cast h
    · obtain ⟨c, hc, hr⟩ := Exp.OracleSpec.polyLogDeriv_prim (K := ℚ) 1 (w := (u : Frac ℚ)) hu
        (r := CompPoly.CPolynomial.C ((N : ℚ) * -c₁)) (by
          rw [Exp.OracleSpec.ofP_C']
          show Frac.C ((N : ℚ) * -c₁) = (Tower.base : Tower 0).D u / u
          rw [eq_ratCast Frac.C, ← h]
          push_cast
          rfl)
      have h2 := congrArg CompPoly.CPolynomial.toPoly hr
      rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly, hd0, zero_div] at h2
      exact Polynomial.C_injective h2
  have hc1 : c₁ = 0 := by
    rcases mul_eq_zero.mp hc0 with h0 | h0
    · exact absurd (Int.cast_eq_zero.mp h0) hN
    · exact neg_eq_zero.mp h0
  refine ⟨-c₀, ?_⟩
  rw [hvf, hc1, neg_zero, Rat.cast_zero, zero_mul, zero_add]

end Risch
