import Risch.Structure.Check
import Risch.Structure.ExpModel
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
          (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) := sorry

/-- **T2: the θ bookkeeping** (open risk 2). The top sum splits into the lifted sum below and the
top step's term; `(T.snoc s).theta (Fin.last n)` is `t` for a log step and `up b` for an exp step
(by definition). -/
theorem combQ_snoc_theta {n : ℕ} (T : Tower n) (s : Step n) (r : Fin n → ℚ) (c : ℚ) :
    combQ (Fin.snoc r c : Fin (n + 1) → ℚ) (T.snoc s).theta =
      Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) := sorry

end Risch
