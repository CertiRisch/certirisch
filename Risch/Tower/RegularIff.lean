import Risch.Tower.Regular
import Risch.Tower.Realization

/-!
# Regularity of one step: Bronstein Thms 5.1.1–5.1.2 in full (ADR 0005, P7)

On a regular tower `T`:

* `IsRegularTower.snoc_log_iff`: adjoining `log u` keeps the tower regular **iff** `u′/u` is
  not a derivative in the level below (Bronstein Thm 5.1.1, p.130). The forward direction
  (the converse of H2a) is new: if `D v = u′/u` then `t − v` is a new constant.
* `IsRegularTower.snoc_exp`, `IsRegularTower.snoc_exp_iff`: adjoining `exp b` keeps it regular
  **iff** `b′` is not the logarithmic derivative of a radical of the level below (Thm 5.1.2,
  p.130). The forward direction (the converse of H2b): if `n·b′ = v′/v` then `tⁿ/v` is a new
  constant.

These reduce the tower check to in-field questions at the level below; the check itself is
`checkTower` (`Risch/Structure/Check.lean`, ADR 0006), proved correct with Cor. 9.3.1 (S6, S7).
-/

namespace Risch

open scoped Differential

/-- **Converse of H2a**: if `u′/u = v′` in the level below, `t − v` is a new constant. -/
theorem not_isRegularTower_snoc_log {n : ℕ} {T : Tower n} {u : Lvl n} (hu : u ≠ 0) {v : Lvl n}
    (hv : T.D v = T.D u / u) : ¬ IsRegularTower (T.snoc (.log u hu)) := fun hreg => by
  have hD : (T.snoc (.log u hu)).D (Lvl.t n - Lvl.up v) = 0 := by
    rw [map_sub, Tower.D_log_t, Tower.D_up, hv, sub_self]
  obtain ⟨q, hq⟩ := hreg _ hD
  exact Lvl.t_ne_up (v + (q : Lvl n)) (by rw [map_add, map_ratCast, ← hq]; ring)

/-- **Thm 5.1.1, p.130, on towers**: a log step keeps a regular tower regular iff `u′/u` is
not a derivative in the level below. -/
theorem IsRegularTower.snoc_log_iff {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {u : Lvl n}
    (hu : u ≠ 0) :
    IsRegularTower (T.snoc (.log u hu)) ↔ ∀ v : Lvl n, T.D v ≠ T.D u / u :=
  ⟨fun hreg _ hv => not_isRegularTower_snoc_log hu hv hreg, hT.snoc_log hu⟩

/-- The level below, as an algebra under the next level. -/
theorem t_zpow_ne_up {n : ℕ} {m : ℤ} (hm : m ≠ 0) (c : Lvl n) :
    Lvl.t n ^ m ≠ Lvl.up c := by
  let _ : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
  have ht := Lvl.transcendental_t n
  have hpow : ∀ (k : ℕ) (c : Lvl n), 0 < k → Lvl.t n ^ k ≠ Lvl.up c := fun k c hk h => by
    apply ht
    refine ⟨Polynomial.X ^ k - Polynomial.C c, ?_, ?_⟩
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
      omega
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h]; exact sub_self _
  intro h
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hpow k c (by omega) (by rwa [zpow_natCast] at h)
  · have hk : 0 < k := by omega
    rw [zpow_neg, zpow_natCast] at h
    have hc : c ≠ 0 := fun hc0 => by
      rw [hc0, map_zero, inv_eq_zero] at h
      exact pow_ne_zero k (Lvl.t_ne_zero n) h
    exact hpow k c⁻¹ hk (by rw [map_inv₀, ← h, inv_inv])

/-- **H2b on towers**: adjoining `exp b` keeps a regular tower regular when `b′` is not the
logarithmic derivative of a radical of the level below. -/
theorem IsRegularTower.snoc_exp {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {b : Lvl n}
    (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical (T.D b)) :
    IsRegularTower (T.snoc (.exp b)) := by
  intro a ha
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hD : Frac.toRF ((T.snoc (.exp b)).D a) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X))
        (Frac.toRF a) :=
    Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
      (Polynomial.C (T.D b) * Polynomial.X)) (Frac.toRF a) = 0 := by
    have e : algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
        (Polynomial.C (T.D b) * Polynomial.X) = RatFunc.C (T.D b) * RatFunc.X := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X]
    exact hD.symm
  obtain ⟨c, hc⟩ := modelNoNewConstants_of_hyperexp (T.D b) hβ _ hz
  have hac : a = Lvl.up c := Frac.toRF_injective (by
    change Frac.toRF a = Frac.toRF (Frac.C c)
    rw [← hc, Frac.toRF_C, RatFunc.algebraMap_eq_C])
  have hc0 : T.D c = 0 := by
    apply Lvl.up_injective
    rw [map_zero, ← Tower.D_up T (.exp b), ← hac, ha]
  obtain ⟨q, hq⟩ := hT c hc0
  exact ⟨q, by rw [hac, hq, map_ratCast]⟩

/-- **Converse of H2b**: if `m·b′ = v′/v` in the level below (`m ≠ 0`), then `tᵏ/w` is a new
constant for suitable `k > 0` and `w`. -/
theorem not_isRegularTower_snoc_exp {n : ℕ} {T : Tower n} {b : Lvl n}
    (hrad : letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) :
    ¬ IsRegularTower (T.snoc (.exp b)) := by
  intro hreg
  let _ : Differential (Lvl n) := ⟨T.D⟩
  obtain ⟨m, v, hm, hv, hmv⟩ := hrad
  -- reduce to a positive exponent: `k·b′ = w′/w`
  obtain ⟨k, w, hk, hw, hkw⟩ : ∃ (k : ℕ) (w : Lvl n), 0 < k ∧ w ≠ 0 ∧
      (k : Lvl n) * T.D b = T.D w / w := by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · refine ⟨k, v, by omega, hv, ?_⟩
      simpa [Differential.logDeriv] using hmv
    · refine ⟨k, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h2 : T.D v⁻¹ / v⁻¹ = -(T.D v / v) := by
        rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
      have hl : Differential.logDeriv v = T.D v / v := rfl
      rw [h2, ← hl, ← hmv]
      push_cast; ring
  -- `tᵏ / w` is a new constant
  have hw' : Lvl.up w ≠ 0 := (map_ne_zero _).mpr hw
  have ht0 : Lvl.t n ≠ 0 := Lvl.t_ne_zero n
  have hD : (T.snoc (.exp b)).D (Lvl.t n ^ k / Lvl.up w) = 0 := by
    have hpow : (T.snoc (.exp b)).D (Lvl.t n ^ k) =
        Lvl.up ((k : Lvl n) * T.D b) * Lvl.t n ^ k := by
      rw [Derivation.leibniz_pow, Tower.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show 0 + k' + 1 - 1 = k' by omega, pow_succ]
      ring
    rw [Derivation.leibniz_div, hpow, Tower.D_up, hkw, smul_eq_mul, smul_eq_mul, map_div₀]
    field_simp
    ring
  obtain ⟨q, hq⟩ := hreg _ hD
  apply t_zpow_ne_up (m := (k : ℤ)) (by exact_mod_cast hk.ne') ((q : Lvl n) * w)
  rw [zpow_natCast, map_mul, map_ratCast, ← hq, div_mul_cancel₀ _ hw']

/-- **Thm 5.1.2, p.130, on towers**: an exp step keeps a regular tower regular iff `b′` is not
the logarithmic derivative of a radical of the level below. -/
theorem IsRegularTower.snoc_exp_iff {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {b : Lvl n} :
    IsRegularTower (T.snoc (.exp b)) ↔
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical (T.D b)) :=
  ⟨fun hreg hrad => not_isRegularTower_snoc_exp hrad hreg, hT.snoc_exp⟩

end Risch
