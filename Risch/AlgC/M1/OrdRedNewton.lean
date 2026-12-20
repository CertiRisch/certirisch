import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Ring.GeomSum
import Risch.Lint.DroppedHyp

/-!
# ADR 0054 `ordRed`: Newton's recursion for `n`-th roots of power series, truncated

* `coeff_pow_add_monomial`: adding `a·tⁱ` (`i ≥ 1`) moves the `i`-th coefficient of the `n`-th power
  by `n·A(0)^{n−1}·a`.
* `newton_coeff`: the recursion `yᵢ = κ·(gᵢ − [tⁱ](Σ_{j<i} yⱼ tʲ)ⁿ)`, `κ·n·y₀^{n−1} = 1`, gives an
  `n`-th root of `g` mod `tᶜ`.
* `coeff_eq_of_pow_coeff_eq`: `n`-th roots with the same unit constant term agree mod `tᶜ` when their
  `n`-th powers do.
-/

namespace Risch.AlgC.M1

open PowerSeries

variable {L : Type*} [Field L]

/-- Adding `a·tⁱ` (`i ≥ 1`) changes the `i`-th coefficient of the `n`-th power by `n·A(0)^{n−1}·a`. -/
lemma coeff_mul_monomial' (Q : PowerSeries L) (k d : ℕ) (b : L) :
    coeff d (Q * monomial k b) = if k ≤ d then b * coeff (d - k) Q else 0 := by
  have hmon : monomial k b = C b * X ^ k := by
    ext m; simp [coeff_monomial, coeff_C_mul_X_pow]
  rw [hmon, ← mul_assoc, coeff_mul_X_pow', mul_comm Q, coeff_C_mul]

lemma coeff_pow_add_monomial (A : PowerSeries L) (a : L) (n i : ℕ) (hi : 1 ≤ i) :
    coeff i ((A + monomial i a) ^ n) = coeff i (A ^ n) + n * (constantCoeff A) ^ (n - 1) * a := by
  rcases n with _ | m
  · simp [coeff_one, show i ≠ 0 by omega]
  rw [add_pow, map_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ x ∈ Finset.range m,
      coeff i (A ^ x * monomial i a ^ (m + 1 - x) * ((m + 1).choose x : L⟦X⟧)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    rw [monomial_pow, mul_comm (A ^ x * _), ← map_natCast (C (R := L)), coeff_C_mul,
      coeff_mul_monomial', if_neg, mul_zero]
    have : 2 ≤ m + 1 - x := by omega
    nlinarith
  rw [hrest, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
    show m + 1 - m = 1 by omega, pow_one, Nat.choose_succ_self_right, mul_comm (A ^ m * _),
    ← map_natCast (C (R := L)), coeff_C_mul, coeff_mul_monomial', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, add_comm, Nat.add_sub_cancel]
  push_cast
  ring

/-- Truncated uniqueness of `n`-th roots: if `Zⁿ ≡ Yⁿ mod tᶜ`, both with the same unit constant term
and `n` invertible, then `Z ≡ Y mod tᶜ`. -/
lemma coeff_eq_of_pow_coeff_eq (n : ℕ) (hn : (n : L) ≠ 0) (Y Z : PowerSeries L) (c : ℕ)
    (h0 : constantCoeff Y = constantCoeff Z) (hY0 : constantCoeff Y ≠ 0)
    (hpow : ∀ i < c, coeff i (Y ^ n) = coeff i (Z ^ n)) :
    ∀ i < c, coeff i Y = coeff i Z := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero] at hn; exact absurd rfl hn
    · exact h
  set S := ∑ k ∈ Finset.range n, Y ^ k * Z ^ (n - 1 - k) with hS
  have hmul : (Y - Z) * S = Y ^ n - Z ^ n := by
    rw [hS, ← Commute.geom_sum₂_mul (Commute.all Y Z) n, mul_comm]
  have hS0 : constantCoeff S = n * (constantCoeff Y) ^ (n - 1) := by
    rw [hS, map_sum]
    have : ∀ k ∈ Finset.range n, constantCoeff (Y ^ k * Z ^ (n - 1 - k)) = constantCoeff Y ^ (n - 1) := by
      intro k hk
      rw [map_mul, map_pow, map_pow, ← h0, ← pow_add]
      congr 1; have := Finset.mem_range.1 hk; omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSu : IsUnit S := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hS0]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero hn (pow_ne_zero _ hY0))
  have hdvd : X ^ c ∣ (Y - Z) * S := by
    rw [hmul, PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, hpow i hi, sub_self]
  have hdvd' : X ^ c ∣ Y - Z := by
    obtain ⟨u, hu⟩ := hSu
    have : Y - Z = ((Y - Z) * S) * ↑u⁻¹ := by rw [mul_assoc, ← hu, Units.mul_inv, mul_one]
    rw [this]; exact Dvd.dvd.mul_right hdvd _
  intro i hi
  have := (PowerSeries.X_pow_dvd_iff.1 hdvd') i hi
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- Powers depend only on lower coefficients. -/
lemma coeff_pow_congr {A A' : PowerSeries L} (c : ℕ)
    (h : ∀ j < c, coeff j A = coeff j A') : ∀ k, ∀ i < c, coeff i (A ^ k) = coeff i (A' ^ k) := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

/-- Newton's recursion gives an `n`-th root of `g` mod `tᶜ`. -/
lemma newton_coeff (n c : ℕ) (g : PowerSeries L) (y : ℕ → L) (κ : L)
    (hκ : κ * (n * y 0 ^ (n - 1)) = 1) (hg0 : y 0 ^ n = coeff 0 g)
    (hy : ∀ i, 1 ≤ i → i < c →
      y i = κ * (coeff i g - coeff i (((trunc i (mk y) : Polynomial L) : PowerSeries L) ^ n))) :
    ∀ i < c, coeff i ((mk y) ^ n) = coeff i g := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hg0]
  · have hagree : ∀ j < i + 1, coeff j (mk y) =
        coeff j (((trunc (i + 1) (mk y) : Polynomial L) : PowerSeries L)) := by
      intro j hj
      rw [Polynomial.coeff_coe, coeff_trunc, if_pos hj]
    rw [coeff_pow_congr (i + 1) hagree n i (by omega), trunc_succ, Polynomial.coe_add,
      Polynomial.coe_monomial, coeff_pow_add_monomial _ _ _ _ hi1, coeff_mk]
    have hc0 : constantCoeff (((trunc i (mk y) : Polynomial L) : PowerSeries L)) = y 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc, if_pos hi1, coeff_mk]
    rw [hc0, hy i hi1 hi]
    linear_combination (coeff i g - coeff i (((trunc i (mk y) : Polynomial L) : PowerSeries L) ^ n)) * hκ

end Risch.AlgC.M1
