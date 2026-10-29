import Risch.Rational.Hermite

/-!
# Sanity tests for Hermite reduction (ADR 0003 §1)

Each test proves the four clauses of `exists_hermite` for explicit `g`, `h`:
`f = g′ + h`, `h.denom` squarefree, `g.denom ∣ f.denom`, `h.denom ∣ f.denom`.
They are stated over a generic `K` of characteristic 0 (ADR 0003 §4,
policy 1), with the derivation `d/dX` of `Risch.instDifferentialRatFunc`, and
specialized to `ℚ` at the end.

The `1/x` test also checks `not_exists_deriv_eq_inv_X`: the `h` there cannot be
moved into `g′`.
-/

namespace Risch.Hermite.Test

open Polynomial
open scoped Differential Risch

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

lemma ι_ofNat (n : ℕ) [n.AtLeastTwo] : ι (no_index (OfNat.ofNat n)) = OfNat.ofNat n :=
  map_ofNat _ n

/-- A certificate `A − q·V = c`, `c ≠ 0` a constant, proves `A` and `V` coprime. -/
lemma isCoprime_of_sub_mul_eq_C {A V q : K[X]} {c : K} (hc : c ≠ 0)
    (h : A - q * V = C c) : IsCoprime A V :=
  ⟨C c⁻¹, -(C c⁻¹ * q), by
    rw [← C_1, ← inv_mul_cancel₀ hc, C_mul, ← h]
    ring⟩

lemma X_ne_zero' : (RatFunc.X : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  exact RatFunc.algebraMap_ne_zero X_ne_zero

lemma denom_inv_X_dvd : (RatFunc.X : RatFunc K)⁻¹.denom ∣ X := by
  simpa [RatFunc.algebraMap_X] using RatFunc.denom_div_dvd (1 : K[X]) X

variable [CharZero K]

lemma X_sq_add_two_ne_zero : (X ^ 2 + 2 : K[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

lemma X_sq_add_two_ne_zero' : (RatFunc.X ^ 2 + 2 : RatFunc K) ≠ 0 := by
  have := RatFunc.algebraMap_ne_zero (X_sq_add_two_ne_zero (K := K))
  simpa only [map_add, map_pow, ι_ofNat, RatFunc.algebraMap_X] using this

/-! ### Polynomial data for Bronstein Example 2.2.1 -/

/-- The numerator of Example 2.2.1. -/
noncomputable abbrev exA : K[X] := X ^ 7 - 24 * X ^ 4 - 4 * X ^ 2 + 8 * X - 8
/-- The denominator of Example 2.2.1, `x²(x² + 2)³`. -/
noncomputable abbrev exD : K[X] := X ^ 8 + 6 * X ^ 6 + 12 * X ^ 4 + 8 * X ^ 2

omit [CharZero K] in
lemma exD_eq : (exD : K[X]) = X ^ 2 * (X ^ 2 + 2) ^ 3 := by ring

lemma exD_ne_zero : (exD : K[X]) ≠ 0 := by
  rw [exD_eq]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ X_sq_add_two_ne_zero)

/-- `A = (x⁶ − 24x³ − 4x + 8)·x − 8` and `A = (x⁵ − 2x³ − 24x² + 4x + 44)·(x² + 2) − 96`,
so `A` is coprime to `D` and `D` divides the reduced denominator of `f`. -/
lemma isCoprime_exA_exD : IsCoprime (exA : K[X]) exD := by
  rw [exD_eq]
  refine (IsCoprime.pow_right ?_).mul_right (IsCoprime.pow_right ?_)
  · refine isCoprime_of_sub_mul_eq_C (q := X ^ 6 - 24 * X ^ 3 - 4 * X + 8) (c := -8)
      (by norm_num) ?_
    rw [C_neg, C_ofNat]
    ring
  · refine isCoprime_of_sub_mul_eq_C (q := X ^ 5 - 2 * X ^ 3 - 24 * X ^ 2 + 4 * X + 44)
      (c := -96) (by norm_num) ?_
    rw [C_neg, C_ofNat]
    ring

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-! ## `1/x² = (−1/x)′ + 0` -/

omit [CharZero K] in
theorem hermite_inv_X_sq :
    (RatFunc.X ^ 2 : RatFunc K)⁻¹ = (-(RatFunc.X : RatFunc K)⁻¹)′ + 0 ∧
      Squarefree (0 : RatFunc K).denom ∧
      (-(RatFunc.X : RatFunc K)⁻¹).denom ∣ (RatFunc.X ^ 2 : RatFunc K)⁻¹.denom ∧
      (0 : RatFunc K).denom ∣ (RatFunc.X ^ 2 : RatFunc K)⁻¹.denom := by
  have hf : (RatFunc.X ^ 2 : RatFunc K)⁻¹ = ι 1 / ι (X ^ 2) := by
    simp [RatFunc.algebraMap_X]
  have hg : -(RatFunc.X : RatFunc K)⁻¹ = ι (-1) / ι X := by
    simp [RatFunc.algebraMap_X, neg_div]
  refine ⟨?_, by simp, ?_, by simp⟩
  · rw [hg, deriv_div_algebraMap _ X_ne_zero, add_zero, hf]
    simp only [derivative_one, derivative_X, map_neg, map_one, map_zero,
      map_pow, RatFunc.algebraMap_X]
    have := X_ne_zero' (K := K)
    field_simp
    ring
  · rw [hg, hf]
    exact (RatFunc.denom_div_dvd _ _).trans ((dvd_pow_self X two_ne_zero).trans
      (dvd_denom_div_of_isCoprime (pow_ne_zero _ X_ne_zero) isCoprime_one_left))

/-! ## `1/x = 0′ + 1/x` -/

omit [CharZero K] in
theorem hermite_inv_X :
    (RatFunc.X : RatFunc K)⁻¹ = (0 : RatFunc K)′ + (RatFunc.X : RatFunc K)⁻¹ ∧
      Squarefree (RatFunc.X : RatFunc K)⁻¹.denom ∧
      (0 : RatFunc K).denom ∣ (RatFunc.X : RatFunc K)⁻¹.denom ∧
      (RatFunc.X : RatFunc K)⁻¹.denom ∣ (RatFunc.X : RatFunc K)⁻¹.denom :=
  ⟨by rw [map_zero, zero_add], irreducible_X.squarefree.squarefree_of_dvd denom_inv_X_dvd,
    by simp, dvd_rfl⟩

/-- In the `1/x` test, `h` cannot be absorbed into `g′`: `1/x` is not a derivative. -/
theorem inv_X_not_deriv : ¬ ∃ g : RatFunc K, g′ = RatFunc.X⁻¹ :=
  not_exists_deriv_eq_inv_X

/-! ## Bronstein Example 2.2.1 (pp.40–41)

`f = (x⁷ − 24x⁴ − 4x² + 8x − 8)/(x⁸ + 6x⁶ + 12x⁴ + 8x²)` has
`g = 1/x + 6x/(x² + 2)² − (x − 3)/(x² + 2)` and `h = 1/x` (printed on p.41). -/

theorem hermite_bronstein_2_2_1 :
    let x : RatFunc K := RatFunc.X
    let f := (x ^ 7 - 24 * x ^ 4 - 4 * x ^ 2 + 8 * x - 8) /
      (x ^ 8 + 6 * x ^ 6 + 12 * x ^ 4 + 8 * x ^ 2)
    let g := 1 / x + 6 * x / (x ^ 2 + 2) ^ 2 - (x - 3) / (x ^ 2 + 2)
    let h := 1 / x
    f = g′ + h ∧ Squarefree h.denom ∧ g.denom ∣ f.denom ∧ h.denom ∣ f.denom := by
  intro x f g h
  have hx := X_ne_zero' (K := K)
  have hx2 := X_sq_add_two_ne_zero' (K := K)
  have hf : f = ι exA / ι exD := by
    simp only [f, x, exA, exD, map_add, map_sub, map_mul, map_pow, ι_ofNat,
      RatFunc.algebraMap_X]
  -- `g` over the common denominator `Q = x(x² + 2)²`
  set N : K[X] := (X ^ 2 + 2) ^ 2 + 6 * X ^ 2 - (X - 3) * X * (X ^ 2 + 2)
  set Q : K[X] := X * (X ^ 2 + 2) ^ 2
  have hQ : Q ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero _ X_sq_add_two_ne_zero)
  have hg : g = ι N / ι Q := by
    simp only [g, N, Q, x, map_add, map_sub, map_mul, map_pow, ι_ofNat,
      RatFunc.algebraMap_X]
    field_simp
  have hh : h = ι 1 / ι X := by simp [h, x, RatFunc.algebraMap_X]
  have hDf : exD ∣ f.denom := hf ▸ dvd_denom_div_of_isCoprime exD_ne_zero isCoprime_exA_exD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg, deriv_div_algebraMap _ hQ, hf, exD_eq]
    simp only [N, Q, exA, h, x, derivative_mul,
      derivative_pow, derivative_X, derivative_ofNat, map_add, map_sub, map_mul, map_pow,
      ι_ofNat, map_natCast, map_one, map_zero, RatFunc.algebraMap_X]
    field_simp
    ring
  · exact irreducible_X.squarefree.squarefree_of_dvd (hh ▸ RatFunc.denom_div_dvd _ _)
  · refine hg ▸ (RatFunc.denom_div_dvd _ _).trans (Dvd.dvd.trans ?_ hDf)
    exact ⟨X * (X ^ 2 + 2), by rw [exD_eq]; ring⟩
  · refine hh ▸ (RatFunc.denom_div_dvd _ _).trans (Dvd.dvd.trans ?_ hDf)
    exact ⟨X * (X ^ 2 + 2) ^ 3, by rw [exD_eq]; ring⟩

/-! ## Specialization to `ℚ` -/

section Rat

local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

example := hermite_inv_X_sq (K := ℚ)
example := hermite_inv_X (K := ℚ)
example := inv_X_not_deriv (K := ℚ)
example := hermite_bronstein_2_2_1 (K := ℚ)

end Rat

end Risch.Hermite.Test
