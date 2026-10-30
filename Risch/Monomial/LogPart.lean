import Risch.Monomial.Normal

/-!
# The logarithmic part in `K(t)` (ADR 0004, T7–T8)

Tools for Rosenlicht's argument (1972 §5, pp.969–970; Bronstein SI-I proof
of Thm 5.5.1, Cases 1a–1b, pp.143–144), on the model `K(t)` with
`Δ = monomialDerivation η(t)`:

* `deriv_div_eq_sum`: `Δu/u = w′/w + Σₚ (aₚ − bₚ)·Δp/p` over a finset of monic
  irreducibles containing the factors of `u = w·∏ p^aₚ / ∏ p^bₚ`;
* `eq_zero_of_valuation_sum_le_one`: at a normal monic irreducible `p₀`, a
  sum `Σₚ dₚ·Δp/p` without pole at `p₀` has `d_{p₀} = 0`;
* `valuation_logDeriv_le`: at a normal `p`, `Δu/u` has at most a simple pole;
* `valuation_le_one_of_deriv_le`: at a normal `p`, if `Δv` has at most a
  simple pole then `v` has no pole.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero UniqueFactorizationMonoid
open scoped Differential

variable {K : Type*} [Field K] [Differential K] (η : K[X])

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "Δ" => monomialDerivation (algebraMap K[X] (RatFunc K) η)

/-- `Δ(c)/c` for `c ∈ K` is `c′/c`. -/
lemma monomialDerivation_div_algebraMap (c : K) :
    Δ (algebraMap K (RatFunc K) c) / algebraMap K (RatFunc K) c =
      algebraMap K (RatFunc K) (Differential.logDeriv c) := by
  rw [monomialDerivation_algebraMap, Differential.logDeriv, map_div₀]

/-- Factorization of a polynomial's logarithmic derivative. -/
lemma deriv_div_polynomial_eq_sum [DecidableEq K] (n : K[X]) (P : Finset K[X])
    (hP : (normalizedFactors n).toFinset ⊆ P) (hP0 : ∀ p ∈ P, p ≠ 0) :
    Δ (φ n) / φ n = algebraMap K (RatFunc K) (Differential.logDeriv n.leadingCoeff) +
      ∑ p ∈ P, ((normalizedFactors n).count p : RatFunc K) * (Δ (φ p) / φ p) := by
  by_cases hn : n = 0
  · subst hn
    simp
  let _ : Differential (RatFunc K) := ⟨Δ⟩
  have hl : n.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hfac : φ n = algebraMap K (RatFunc K) n.leadingCoeff *
      ∏ p ∈ P, (φ p) ^ (normalizedFactors n).count p := by
    conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors n,
      Finset.prod_multiset_count_of_subset _ P hP]
    rw [map_mul, map_prod, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    simp only [map_pow]
  have hpow : ∀ p ∈ P, (φ p) ^ (normalizedFactors n).count p ≠ 0 := fun p hp =>
    pow_ne_zero _ (RatFunc.algebraMap_ne_zero (hP0 p hp))
  change Differential.logDeriv (φ n) = _
  rw [hfac, Differential.logDeriv_mul _ _ ((_root_.map_ne_zero _).mpr hl)
      (Finset.prod_ne_zero_iff.mpr hpow),
    Differential.logDeriv_prod _ _ _ hpow]
  congr 1
  · exact monomialDerivation_div_algebraMap η _
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Differential.logDeriv_pow]
    rfl

/-- **Factorization of `Δu/u`** over monic irreducibles `P` containing the
factors of `u`'s numerator and denominator. -/
lemma deriv_div_eq_sum [DecidableEq K] (u : RatFunc K) (P : Finset K[X])
    (hPn : (normalizedFactors u.num).toFinset ⊆ P)
    (hPd : (normalizedFactors u.denom).toFinset ⊆ P) (hP0 : ∀ p ∈ P, p ≠ 0) :
    Δ u / u = algebraMap K (RatFunc K) (Differential.logDeriv u.num.leadingCoeff) +
      ∑ p ∈ P, (((normalizedFactors u.num).count p : RatFunc K) -
        (normalizedFactors u.denom).count p) * (Δ (φ p) / φ p) := by
  by_cases hu : u = 0
  · subst hu
    simp
  let _ : Differential (RatFunc K) := ⟨Δ⟩
  have hn : φ u.num ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hu)
  have hd : φ u.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero u)
  have h1 := deriv_div_polynomial_eq_sum η u.num P hPn hP0
  have h2 := deriv_div_polynomial_eq_sum η u.denom P hPd hP0
  rw [(RatFunc.monic_denom u).leadingCoeff, Differential.logDeriv_one, map_zero, zero_add] at h2
  change Differential.logDeriv u = _
  conv_lhs => rw [← RatFunc.num_div_denom u]
  rw [Differential.logDeriv_div _ _ hn hd]
  change Δ (φ u.num) / φ u.num - Δ (φ u.denom) / φ u.denom = _
  rw [h1, h2, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

section Normal

variable {p : K[X]} (hp : Irreducible p)

local notation "ν" => valuationAt hp

include hp

/-- At a normal `p`, `Δu/u` has at most a simple pole. -/
lemma valuation_logDeriv_le (hn : ¬ p ∣ Differential.implicitDeriv η p) (u : RatFunc K) :
    ν (Δ u / u) ≤ exp (1 : ℤ) := by
  by_cases hu : u = 0
  · subst hu
    simp
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hu
  have h1 := valuation_logDeriv_sub_le_one hp η hu he
  have h2 := valuation_logDeriv_self hp η hn
  have he1 : ν (e : RatFunc K) ≤ 1 := by
    rw [← map_intCast φ e]
    exact valuation_algebraMap_le_one hp _
  rw [show Δ u / u = (Δ u / u - e * (Δ (φ p) / φ p)) + e * (Δ (φ p) / φ p) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le (h1.trans ?_) ?_)
  · rw [← exp_zero]
    exact exp_le_exp.mpr (by norm_num)
  · rw [map_mul, h2]
    calc ν (e : RatFunc K) * exp (1 : ℤ) ≤ 1 * exp (1 : ℤ) := by gcongr
      _ = exp (1 : ℤ) := one_mul _

/-- At a normal `p`, if `Δv` has at most a simple pole, `v` has no pole. -/
lemma valuation_le_one_of_deriv_le [CharZero K] (hn : ¬ p ∣ Differential.implicitDeriv η p)
    {v : RatFunc K} (hv : ν (Δ v) ≤ exp (1 : ℤ)) : ν v ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hv0 : v ≠ 0 := by rintro rfl; simp at hlt
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hv0
  rw [he, ← exp_zero, exp_lt_exp] at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, -e = (r : ℤ) + 1 := ⟨(-e - 1).toNat, by omega⟩
  rw [hr] at he
  have := valuation_deriv_of_pole hp η hn he
  rw [this, exp_le_exp] at hv
  omega

/-- **Killing a coefficient**: at a normal monic irreducible `p ∈ P` (all of
`P` monic irreducible), a sum `Σ_{q ∈ P} d_q·Δq/q` with no pole at `p` has
`d_p = 0`. -/
lemma eq_zero_of_valuation_sum_le_one (hm : p.Monic) (hn : ¬ p ∣ Differential.implicitDeriv η p)
    (P : Finset K[X]) (hP : ∀ q ∈ P, Irreducible q ∧ q.Monic) (hpP : p ∈ P) (d : K[X] → K)
    (h : ν (∑ q ∈ P, algebraMap K (RatFunc K) (d q) * (Δ (φ q) / φ q)) ≤ 1) : d p = 0 := by
  classical
  by_contra hd
  rw [← Finset.add_sum_erase _ _ hpP] at h
  have hrest : ν (∑ q ∈ P.erase p, algebraMap K (RatFunc K) (d q) * (Δ (φ q) / φ q)) ≤ 1 := by
    refine Valuation.map_sum_le _ fun q hq => ?_
    obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
    have hpq : ¬ p ∣ q := fun hdvd =>
      hqp (eq_of_monic_of_associated (hP q hqP).2 hm
        ((hp.associated_of_dvd (hP q hqP).1 hdvd).symm))
    rw [map_mul, map_div₀, (valuation_algebraMap_eq_one_iff hp q).mpr hpq, div_one,
      monomialDerivation_algebraMap_eq_implicitDeriv]
    calc ν (algebraMap K (RatFunc K) (d q)) * ν (φ (Differential.implicitDeriv η q)) ≤ 1 * 1 := by
          gcongr
          · rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
            exact valuation_algebraMap_le_one hp _
          · exact valuation_algebraMap_le_one hp _
      _ = 1 := one_mul _
  have hterm : ν (algebraMap K (RatFunc K) (d p) * (Δ (φ p) / φ p)) = exp (1 : ℤ) := by
    rw [map_mul, valuation_algebraMap_const hp hd, valuation_logDeriv_self hp η hn, one_mul]
  have hlt : ν (∑ q ∈ P.erase p, algebraMap K (RatFunc K) (d q) * (Δ (φ q) / φ q)) <
      ν (algebraMap K (RatFunc K) (d p) * (Δ (φ p) / φ p)) := by
    rw [hterm]
    exact hrest.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ hlt, hterm] at h
  exact absurd (exp_le_exp.mp (h.trans (exp_zero (M := ℤ)).ge)) (by norm_num)

end Normal

end Risch
