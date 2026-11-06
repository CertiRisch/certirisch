import Risch.DifferentialAlgebra.MonomialDerivation
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.PID

/-!
# Pole orders in `K(t)` (ADR 0004, T5)

For the derivation `Δ = monomialDerivation η(t)` of `K(t)` (so `t′ = η(t)`)
and an irreducible `p ∈ K[t]`, we use Mathlib's `p`-adic valuation `ν` on
`K(t) = RatFunc K` (`IsDedekindDomain.HeightOneSpectrum.valuation`). In
multiplicative notation, `ν x ≤ 1` means `x` has no pole at `p`, and
`ν p = exp (-1)`. `p` is **normal** if `p ∤ D p`, where `D = implicitDeriv η`
is `Δ` on polynomials (Bronstein SI-I Def. 3.4.2, p.92).

* `valuation_deriv_le_one`: no pole at `p` ⇒ `Δ x` has no pole at `p`.
* `valuation_deriv_of_pole` (Bronstein SI-I Thm 4.4.2(i), p.120, for normal
  `p`): a pole of order `r ≥ 1` becomes a pole of order `r + 1`. Phase 1's
  `exists_eq_algebraMap_of_deriv_mul` is the case `K` constant, `t′ = 1`.
* `valuation_logDeriv_sub_le_one`: `u′/u − e·p′/p` has no pole at `p`, where
  `e` is the order of `u` at `p`; so (`p` normal) `u′/u` has at most a
  simple pole there (Bronstein SI-I Cor. 4.4.2, p.122).
* `eq_algebraMap_num_of_valuation_le_one`: no pole anywhere ⇒ polynomial.

This replaces the "partial-fraction uniqueness" item of ADR 0004 T5: the
Liouville arguments only need pole orders.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero
open scoped Differential

variable {K : Type*} [Field K]

/-- The height-one prime `(p)` of `K[X]`, for `p` irreducible. -/
noncomputable def heightOneOfIrreducible {p : K[X]} (hp : Irreducible p) :
    HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {p}
  isPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  ne_bot := by simpa using hp.ne_zero

/-- The `p`-adic valuation on `K(t)`, for `p` irreducible. -/
noncomputable abbrev valuationAt {p : K[X]} (hp : Irreducible p) : Valuation (RatFunc K) ℤᵐ⁰ :=
  (heightOneOfIrreducible hp).valuation (RatFunc K)

section Valuation

variable {p : K[X]} (hp : Irreducible p)

local notation "ν" => valuationAt hp

include hp

lemma valuation_algebraMap_le_one (q : K[X]) : ν (algebraMap K[X] (RatFunc K) q) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one _ q

lemma valuation_algebraMap_lt_one_iff (q : K[X]) :
    ν (algebraMap K[X] (RatFunc K) q) < 1 ↔ p ∣ q := by
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton

lemma valuation_algebraMap_eq_one_iff (q : K[X]) :
    ν (algebraMap K[X] (RatFunc K) q) = 1 ↔ ¬ p ∣ q := by
  rw [← valuation_algebraMap_lt_one_iff hp, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (valuation_algebraMap_le_one hp q) h⟩

lemma valuation_algebraMap_self : ν (algebraMap K[X] (RatFunc K) p) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ hp.ne_zero rfl

lemma valuation_algebraMap_self_lt_one : ν (algebraMap K[X] (RatFunc K) p) < 1 :=
  (valuation_algebraMap_lt_one_iff hp p).mpr dvd_rfl

/-- A nonzero element of `K` has valuation `1`. -/
lemma valuation_algebraMap_const {c : K} (hc : c ≠ 0) : ν (algebraMap K (RatFunc K) c) = 1 := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, valuation_algebraMap_eq_one_iff hp]
  intro h
  exact hp.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 c hc)))

/-- `x` has no pole at `p` iff `p` does not divide its reduced denominator. -/
lemma valuation_le_one_iff (x : RatFunc K) : ν x ≤ 1 ↔ ¬ p ∣ x.denom := by
  have hd : algebraMap K[X] (RatFunc K) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀]
  constructor
  · intro h hdvd
    have hlt := (valuation_algebraMap_lt_one_iff hp _).mpr hdvd
    have hnum : ¬ p ∣ x.num := fun hn =>
      hp.not_isUnit ((RatFunc.isCoprime_num_denom x).isUnit_of_dvd' hn hdvd)
    rw [(valuation_algebraMap_eq_one_iff hp _).mpr hnum, one_div] at h
    have h0 : ν (algebraMap K[X] (RatFunc K) x.denom) ≠ 0 := (Valuation.ne_zero_iff _).mpr hd
    exact absurd ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h) (not_le.mpr hlt)
  · intro h
    rw [(valuation_algebraMap_eq_one_iff hp _).mpr h, div_one]
    exact valuation_algebraMap_le_one hp _

/-- The order of `x ≠ 0` at `p`, as an exponent: `ν x = exp (-e)`. -/
lemma exists_valuation_eq_exp {x : RatFunc K} (hx : x ≠ 0) : ∃ e : ℤ, ν x = exp (-e) :=
  ⟨-(ν x).log, by rw [neg_neg, exp_log ((Valuation.ne_zero_iff _).mpr hx)]⟩

variable [Differential K] (η : K[X])

omit hp in
/-- On polynomials, `Δ` is Mathlib's `implicitDeriv η`. -/
lemma monomialDerivation_algebraMap_eq_implicitDeriv (q : K[X]) :
    monomialDerivation (algebraMap K[X] (RatFunc K) η) (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Differential.implicitDeriv η q) := by
  rw [monomialDerivation_algebraMap_polynomial, Differential.implicitDeriv]
  simp [smul_eq_mul]

/-- **No pole stays no pole.** -/
lemma valuation_deriv_le_one {x : RatFunc K} (hx : ν x ≤ 1) :
    ν (monomialDerivation (algebraMap K[X] (RatFunc K) η) x) ≤ 1 := by
  rw [valuation_le_one_iff hp] at hx
  have hd : algebraMap K[X] (RatFunc K) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv,
    monomialDerivation_algebraMap_eq_implicitDeriv, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← map_mul, ← map_mul, ← map_sub, map_mul, map_pow, map_inv₀,
    (valuation_algebraMap_eq_one_iff hp _).mpr hx, inv_one, one_pow, one_mul]
  exact valuation_algebraMap_le_one hp _

omit hp in
/-- `(a·Pⁿ)′/(a·Pⁿ) = a′/a + n·P′/P`. -/
lemma monomialDerivation_mul_pow_div (a P : RatFunc K) (ha : a ≠ 0) (hP : P ≠ 0) (n : ℕ) :
    monomialDerivation (algebraMap K[X] (RatFunc K) η) (a * P ^ n) / (a * P ^ n) =
      monomialDerivation (algebraMap K[X] (RatFunc K) η) a / a +
        n * (monomialDerivation (algebraMap K[X] (RatFunc K) η) P / P) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases n with _ | n
  · simp
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- **Pole orders** (Bronstein SI-I Thm 4.4.2(i), p.120): at a normal `p`, a
pole of order `r + 1` becomes a pole of order `r + 2`. -/
theorem valuation_deriv_of_pole [CharZero K] (hn : ¬ p ∣ Differential.implicitDeriv η p)
    {x : RatFunc K} {r : ℕ} (hx : ν x = exp ((r : ℤ) + 1)) :
    ν (monomialDerivation (algebraMap K[X] (RatFunc K) η) x) = exp ((r : ℤ) + 2) := by
  set Δ := monomialDerivation (algebraMap K[X] (RatFunc K) η) with hΔ
  set P := algebraMap K[X] (RatFunc K) p with hPdef
  have hP0 : P ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hνP : ν P = exp (-1 : ℤ) := valuation_algebraMap_self hp
  set h := x * P ^ (r + 1) with hh
  have hνh : ν h = 1 := by
    rw [hh, map_mul, map_pow, hx, hνP, ← exp_nsmul, ← exp_add, exp_eq_one]
    ring
  have hxh : x = h / P ^ (r + 1) := by
    rw [hh, mul_div_cancel_right₀ _ (pow_ne_zero _ hP0)]
  have key : Δ x * P ^ (r + 2) = P * Δ h - (r + 1 : RatFunc K) * h * Δ P := by
    rw [hxh, Derivation.leibniz_div, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hΔh : ν (P * Δ h) < 1 := by
    rw [map_mul]
    calc ν P * ν (Δ h) ≤ ν P * 1 := by
          gcongr
          exact valuation_deriv_le_one hp η hνh.le
      _ = ν P := mul_one _
      _ < 1 := valuation_algebraMap_self_lt_one hp
  have hr : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hΔP : ν (Δ P) = 1 := by
    rw [hPdef, hΔ, monomialDerivation_algebraMap_eq_implicitDeriv,
      valuation_algebraMap_eq_one_iff hp]
    exact hn
  have hsec : ν ((r + 1 : RatFunc K) * h * Δ P) = 1 := by
    have : (r + 1 : RatFunc K) = algebraMap K (RatFunc K) ((r + 1 : ℕ) : K) := by simp
    rw [map_mul, map_mul, this, valuation_algebraMap_const hp hr, hνh, hΔP, one_mul, one_mul]
  have hsum : ν (P * Δ h - (r + 1 : RatFunc K) * h * Δ P) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (hsec ▸ hΔh), hsec]
  have hmul := congrArg ν key
  rw [map_mul, map_pow, hνP, hsum, ← exp_nsmul] at hmul
  rw [eq_inv_of_mul_eq_one_left hmul, ← exp_neg]
  congr 1
  ring

/-- **Logarithmic derivatives** (Bronstein SI-I Cor. 4.4.2, p.122): if
`ν u = exp (-e)`, then `u′/u − e·p′/p` has no pole at `p`. -/
theorem valuation_logDeriv_sub_le_one {u : RatFunc K} (hu : u ≠ 0) {e : ℤ}
    (he : ν u = exp (-e)) :
    ν (monomialDerivation (algebraMap K[X] (RatFunc K) η) u / u -
      e * (monomialDerivation (algebraMap K[X] (RatFunc K) η) (algebraMap K[X] (RatFunc K) p) /
        algebraMap K[X] (RatFunc K) p)) ≤ 1 := by
  set Δ := monomialDerivation (algebraMap K[X] (RatFunc K) η)
  set P := algebraMap K[X] (RatFunc K) p
  have hP0 : P ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hνP : ν P = exp (-1 : ℤ) := valuation_algebraMap_self hp
  -- `h` has order 0 at `p`; then `Δh/h` has no pole there
  have hlog : ∀ h : RatFunc K, h ≠ 0 → ν h = 1 → ν (Δ h / h) ≤ 1 := fun h _ hh => by
    rw [map_div₀, hh, div_one]
    exact valuation_deriv_le_one hp η hh.le
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · -- `u = h·Pⁿ`
    set h := u / P ^ n
    have hh0 : h ≠ 0 := div_ne_zero hu (pow_ne_zero _ hP0)
    have hνh : ν h = 1 := by
      rw [map_div₀, map_pow, he, hνP, ← exp_nsmul, ← exp_sub, exp_eq_one]
      simp
    have hu' : u = h * P ^ n := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hP0)]
    have := monomialDerivation_mul_pow_div η h P hh0 hP0 n
    rw [← hu'] at this
    rw [this, Int.cast_natCast, add_sub_cancel_right]
    exact hlog h hh0 hνh
  · -- `h = u·Pⁿ`
    set h := u * P ^ n
    have hh0 : h ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hP0)
    have hνh : ν h = 1 := by
      rw [map_mul, map_pow, he, hνP, ← exp_nsmul, ← exp_add, exp_eq_one]
      simp
    have := monomialDerivation_mul_pow_div η u P hu hP0 n
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add, ← this]
    exact hlog h hh0 hνh

/-- At a normal `p`, `p′/p` has a simple pole. -/
lemma valuation_logDeriv_self (hn : ¬ p ∣ Differential.implicitDeriv η p) :
    ν (monomialDerivation (algebraMap K[X] (RatFunc K) η) (algebraMap K[X] (RatFunc K) p) /
      algebraMap K[X] (RatFunc K) p) = exp (1 : ℤ) := by
  rw [map_div₀, monomialDerivation_algebraMap_eq_implicitDeriv,
    (valuation_algebraMap_eq_one_iff hp _).mpr hn, valuation_algebraMap_self hp, one_div,
    ← exp_neg, neg_neg]

end Valuation

/-- **No poles ⇒ polynomial.** -/
theorem eq_algebraMap_num_of_valuation_le_one {x : RatFunc K}
    (h : ∀ (p : K[X]) (hp : Irreducible p), valuationAt hp x ≤ 1) :
    x = algebraMap K[X] (RatFunc K) x.num := by
  have hd : x.denom = 1 := by
    by_contra hne
    have hnu : ¬ IsUnit x.denom := fun hu => hne ((RatFunc.monic_denom x).eq_one_of_isUnit hu)
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero x)
    exact (valuation_le_one_iff hp x).mp (h p hp) hpd
  conv_lhs => rw [← RatFunc.num_div_denom x, hd, map_one, div_one]

/-- **Poles only at `t` ⇒ `q/tᵏ`.** -/
theorem exists_eq_div_X_pow_of_valuation_le_one {x : RatFunc K}
    (h : ∀ (p : K[X]) (hp : Irreducible p), ¬ p ∣ X → valuationAt hp x ≤ 1) :
    ∃ (q : K[X]) (k : ℕ),
      x = algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) X ^ k := by
  obtain ⟨d₀, hd, hX⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.denom (RatFunc.denom_ne_zero x) 0
  set k := x.denom.rootMultiplicity 0
  simp only [map_zero, sub_zero] at hd hX
  have hd₀ : d₀ ≠ 0 := by
    rintro rfl
    exact RatFunc.denom_ne_zero x (by rw [hd, mul_zero])
  have hu : IsUnit d₀ := by
    by_contra hnu
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd₀
    have hpX : ¬ p ∣ X := fun hpX =>
      hX ((hp.associated_of_dvd irreducible_X hpX).dvd_iff_dvd_left.mp hpd)
    exact (valuation_le_one_iff hp x).mp (h p hp hpX) (hd ▸ dvd_mul_of_dvd_right hpd _)
  obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu
  have hc0 : c ≠ 0 := hc.1.ne_zero
  refine ⟨x.num * Polynomial.C c⁻¹, k, ?_⟩
  have hCc : algebraMap K[X] (RatFunc K) (Polynomial.C c⁻¹) =
      (algebraMap K[X] (RatFunc K) (Polynomial.C c))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, map_one]
  have hC : algebraMap K[X] (RatFunc K) (Polynomial.C c) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc0)
  have hX0 : algebraMap K[X] (RatFunc K) X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [hd, ← hc.2, map_mul, map_mul, map_pow, hCc]
  field_simp

end Risch
