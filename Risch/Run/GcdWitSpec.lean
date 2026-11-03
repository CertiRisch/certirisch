import Risch.Run.Pipeline

/-!
# Correctness of the extended Euclid producer (ADR 0005 P10c, producer correctness)

`xgcdUFuel` (unscaled Euclid with Bézout tracking) with enough fuel returns a gcd with its
Bézout coefficients; `gcdWit` then passes `GcdEvX.check`, and its `g` is monic unless both inputs
vanish. Used by `paramAns_isSome` (the pipeline's gcd witnesses) and by the (b′) producer.
-/

namespace Risch.Run

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- `divR` on representatives is field division. -/
theorem toPoly_divR (p q : Poly K) : (CPolynomial.divR p q).toPoly = p.toPoly / q.toPoly := by
  rw [divR_eq]; exact div_toPoly_eq_div _ _

/-- **Extended Euclid is correct**: the Bézout identity is kept, and the result is associated to
the gcd of the two current remainders. -/
theorem xgcdUFuel_spec (a b : Poly K) :
    ∀ (fuel : ℕ) (r₀ r₁ s₀ s₁ t₀ t₁ : Poly K), s₀ * a + t₀ * b = r₀ → s₁ * a + t₁ * b = r₁ →
      r₁.toPoly.degree < fuel →
      (xgcdUFuel fuel r₀ r₁ s₀ s₁ t₀ t₁).2.1 * a + (xgcdUFuel fuel r₀ r₁ s₀ s₁ t₀ t₁).2.2 * b =
          (xgcdUFuel fuel r₀ r₁ s₀ s₁ t₀ t₁).1 ∧
        Associated (xgcdUFuel fuel r₀ r₁ s₀ s₁ t₀ t₁).1.toPoly
          (EuclideanDomain.gcd r₀.toPoly r₁.toPoly)
  | 0, r₀, r₁, s₀, s₁, t₀, t₁, h0, _, hf => by
    have hq : r₁ = 0 := (toPoly_eq_zero_iff r₁).mp
      (Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hf))
    subst hq
    refine ⟨h0, ?_⟩
    rw [xgcdUFuel, toPoly_zero, EuclideanDomain.gcd_zero_right]
  | f + 1, r₀, r₁, s₀, s₁, t₀, t₁, h0, h1, hf => by
    by_cases hr : r₁ = 0
    · subst hr
      simp only [xgcdUFuel, ite_true]
      refine ⟨h0, ?_⟩
      rw [toPoly_zero, EuclideanDomain.gcd_zero_right]
    · have hrp : r₁.toPoly ≠ 0 := (toPoly_eq_zero_iff r₁).not.mpr hr
      simp only [xgcdUFuel, hr, ite_false]
      have hmod : (r₀ - CPolynomial.divR r₀ r₁ * r₁).toPoly = r₀.toPoly % r₁.toPoly := by
        rw [toPoly_sub, toPoly_mul, toPoly_divR, EuclideanDomain.mod_eq_sub_mul_div,
          mul_comm]
      have h2 : (s₀ - CPolynomial.divR r₀ r₁ * s₁) * a + (t₀ - CPolynomial.divR r₀ r₁ * t₁) * b =
          r₀ - CPolynomial.divR r₀ r₁ * r₁ := by
        rw [← h0, ← h1]; ring
      have hf' : (r₀ - CPolynomial.divR r₀ r₁ * r₁).toPoly.degree < f := by
        rw [hmod]
        exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hrp) (Order.le_of_lt_succ hf)
      obtain ⟨hb, ha⟩ := xgcdUFuel_spec a b f _ _ _ _ _ _ h1 h2 hf'
      refine ⟨hb, ha.trans ?_⟩
      rw [hmod]
      refine associated_of_dvd_dvd ?_ ?_
      · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_left _ _)
        exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_left _ _)).mp
          (EuclideanDomain.gcd_dvd_right _ _)
      · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) ?_
        exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_right _ _)).mpr
          (EuclideanDomain.gcd_dvd_left _ _)

/-- The fuel of `gcdWit` suffices. -/
theorem gcdWit_fuel (a b : Poly K) : b.toPoly.degree < (a.val.size + b.val.size + 1 : ℕ) := by
  have hqdeg : b.toPoly.degree < b.val.size := by
    rw [← degree_toPoly]
    exact mem_degreeLT.mp (mem_degreeLT_iff_size_le.mpr le_rfl)
  have hle : b.val.size ≤ a.val.size + b.val.size + 1 := by omega
  exact lt_of_lt_of_le hqdeg (WithBot.coe_le_coe.2 hle)

/-- The raw Euclid result of `gcdWit`. -/
theorem gcdWit_xgcd (a b : Poly K) :
    let x := xgcdUFuel (a.val.size + b.val.size + 1) a b 1 0 0 1
    x.2.1 * a + x.2.2 * b = x.1 ∧ Associated x.1.toPoly (EuclideanDomain.gcd a.toPoly b.toPoly) :=
  xgcdUFuel_spec a b _ a b 1 0 0 1 (by ring) (by ring) (gcdWit_fuel a b)

/-- **`gcdWit` is a gcd witness** (passes `GcdEvX.check`), and `g` is the gcd up to a unit. -/
theorem gcdWit_check (a b : Poly K) :
    (gcdWit a b).check a b = true ∧
      Associated (gcdWit a b).g.toPoly (EuclideanDomain.gcd a.toPoly b.toPoly) := by
  obtain ⟨hbez, hass⟩ := gcdWit_xgcd a b
  set x := xgcdUFuel (a.val.size + b.val.size + 1) a b 1 0 0 1
  set c : K := x.1.leadingCoeff⁻¹
  have hg : (gcdWit a b).g = x.1 * CPolynomial.C c := rfl
  have hgP : (gcdWit a b).g.toPoly = x.1.toPoly * Polynomial.C c := by
    rw [hg, toPoly_mul, C_toPoly]
  -- the scaled `g` is still associated to the gcd
  have hgass : Associated (gcdWit a b).g.toPoly (EuclideanDomain.gcd a.toPoly b.toPoly) := by
    by_cases hx : x.1.toPoly = 0
    · rw [hgP, hx, MulZeroClass.zero_mul]; rw [hx] at hass; exact hass
    · have hc : c ≠ 0 := inv_ne_zero (by
        rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hx)
      rw [hgP]
      exact (associated_mul_unit_left _ _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).trans
        hass
  refine ⟨?_, hgass⟩
  have hdvd : ∀ p : Poly K, (gcdWit a b).g.toPoly ∣ p.toPoly →
      p = (gcdWit a b).g * CPolynomial.divR p (gcdWit a b).g := fun p hp => by
    apply toPoly_injective
    rw [toPoly_mul, toPoly_divR]
    by_cases h0 : (gcdWit a b).g.toPoly = 0
    · rw [h0] at hp ⊢; rw [zero_dvd_iff.mp hp, MulZeroClass.zero_mul]
    · exact (EuclideanDomain.mul_div_cancel' h0 hp).symm
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hdvd a (hgass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
    hdvd b (hgass.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))⟩, ?_⟩
  show x.2.1 * CPolynomial.C c * a + x.2.2 * CPolynomial.C c * b = x.1 * CPolynomial.C c
  rw [← hbez]; ring

/-- **`gcdWit`'s `g` is monic** unless both inputs vanish. -/
theorem gcdWit_monic (a b : Poly K) (hab : a ≠ 0 ∨ b ≠ 0) : (gcdWit a b).g.leadingCoeff = 1 := by
  obtain ⟨-, hass⟩ := gcdWit_xgcd a b
  set x := xgcdUFuel (a.val.size + b.val.size + 1) a b 1 0 0 1
  have hx : x.1.toPoly ≠ 0 := by
    intro h0
    rw [h0] at hass
    have := EuclideanDomain.gcd_eq_zero_iff.mp (associated_zero_iff_eq_zero _ |>.mp hass.symm)
    rcases hab with h | h
    · exact h ((toPoly_eq_zero_iff a).mp this.1)
    · exact h ((toPoly_eq_zero_iff b).mp this.2)
  show (x.1 * CPolynomial.C x.1.leadingCoeff⁻¹).leadingCoeff = 1
  rw [leadingCoeff_toPoly, toPoly_mul, C_toPoly, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, ← leadingCoeff_toPoly]
  exact mul_inv_cancel₀ (by rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hx)

end Risch.Run
