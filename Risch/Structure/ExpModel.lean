import Risch.Monomial.Liouville

/-!
# The exponential model keeps track of `v` (ADR 0006, timebox T0)

T8 (`exists_liouville_form_exp`) shows that `A = Σ cᵢ·uᵢ′/uᵢ + v′` on the exponential model
`K(t)`, with `A ∈ K`, has a Liouville form over `K`, but its conclusion forgets `v`. Its proof
shows more: **`v` itself lies in `K`** (Rosenlicht 1972 p.970: `v = q/tᵏ`, then `v ∈ K`). This
file states that, with T8's argument up to that point.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero UniqueFactorizationMonoid
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **T8, tracked** (Rosenlicht 1972 p.970): on the exponential model, if
`A = Σ cᵢ·uᵢ′/uᵢ + v′` with `A ∈ K`, then `v ∈ K`. The argument is T8's
(`exists_liouville_form_exp`), stopped once `v` is known. -/
theorem mem_range_of_liouville_eq_exp [CharZero K] {β : K}
    (hnc : ModelNoNewConstants (C β * X)) (A : K) {ι : Type} [Fintype ι] (c : ι → K)
    (u : ι → RatFunc K) (v : RatFunc K)
    (h' : algebraMap K (RatFunc K) A = ∑ x, algebraMap K (RatFunc K) (c x) *
      (monomialDerivation (φ (C β * X)) (u x) / u x) + monomialDerivation (φ (C β * X)) v) :
    v ∈ (algebraMap K (RatFunc K)).range := by
  classical
  have hnorm : ∀ p (hp : Irreducible p), ¬ p ∣ X →
      ¬ p ∣ Differential.implicitDeriv (C β * X) p := fun p hp hpX =>
    not_dvd_implicitDeriv_of_hyperexp β hnc hp hpX
  -- 1. `v = q/tᵏ`
  obtain ⟨q, k, hv⟩ := exists_eq_div_X_pow_of_valuation_le_one fun p hp hpX =>
    valuation_le_one_of_eq hp (hnorm p hp hpX) A c u v h'
  -- 2. the logarithmic part
  obtain ⟨P, d, hP, -, hsum⟩ := exists_sum_logDeriv_eq (C β * X) c u
  set L := ∑ x, c x * Differential.logDeriv (u x).num.leadingCoeff
  have hrest : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) =
        algebraMap K (RatFunc K) (A - L) - monomialDerivation (φ (C β * X)) v := by
    rw [map_sub (algebraMap K (RatFunc K)), h', hsum]
    ring
  have hX0 : φ X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hpX : ∀ p ∈ P, p ≠ X → ¬ p ∣ X := fun p hpP hne hdvd =>
    hne (eq_of_monic_of_associated (hP p hpP).2 monic_X
      ((hP p hpP).1.associated_of_dvd irreducible_X hdvd))
  have hd0 : ∀ p ∈ P, p ≠ X → d p = 0 := fun p hpP hne =>
    eq_zero_of_valuation_sum_le_one (C β * X) (hP p hpP).1 (hP p hpP).2
      (hnorm p (hP p hpP).1 (hpX p hpP hne)) P hP hpP d (by
        rw [hrest, hv, monomialDerivation_div_X_pow]
        refine (Valuation.map_sub _ _ _).trans
          (max_le (valuationAt_algebraMap_le_one _ _) ?_)
        rw [map_div₀, map_pow, (valuation_algebraMap_eq_one_iff (hP p hpP).1 X).mpr
          (hpX p hpP hne), one_pow, div_one]
        exact valuation_algebraMap_le_one _ _)
  -- only `p = t` survives: `Δt/t = β`
  set dX := if X ∈ P then d X else 0
  have hβ : monomialDerivation (φ (C β * X)) (φ X) / φ X = algebraMap K (RatFunc K) β := by
    rw [monomialDerivation_X_of_hyperexp, map_mul, mul_div_cancel_right₀ _ hX0,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hsumX : ∑ p ∈ P, algebraMap K (RatFunc K) (d p) *
      (monomialDerivation (φ (C β * X)) (φ p) / φ p) =
        algebraMap K (RatFunc K) (dX * β) := by
    by_cases hXP : X ∈ P
    · rw [Finset.sum_eq_single_of_mem X hXP
        (fun p hp hne => by rw [hd0 p hp hne, map_zero, zero_mul]), hβ, ← map_mul]
      simp [dX, hXP]
    · rw [Finset.sum_eq_zero (fun p hp => by
        rw [hd0 p hp (fun h => hXP (h ▸ hp)), map_zero, zero_mul])]
      simp [dX, hXP]
  -- 3. `Δv ∈ K`, so `v ∈ K`
  have hΔv : monomialDerivation (φ (C β * X)) v = algebraMap K (RatFunc K) (A - L - dX * β) := by
    rw [map_sub (algebraMap K (RatFunc K)), ← hsumX, hrest]
    ring
  obtain ⟨v₀, hv₀⟩ := mem_range_of_deriv_mem_range_of_hyperexp β hnc q k
    (by rw [← hv, hΔv]; exact ⟨_, rfl⟩)
  exact ⟨v₀, hv₀.trans hv.symm⟩

end Risch
