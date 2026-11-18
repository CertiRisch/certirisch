import Risch.G5.DiscData

/-!
# ADR 0038 S1, part 3: `ψ₀ ≡ tᴷ (mod p)` on sheet `0`

`sheet_sub_small`: if the coordinates `b` satisfy Lemma S′'s congruences (`b₀ ≡ (x − x_A)ᴷ`,
`b_j ≡ 0` for `j ≥ 1`, mod `p`) and `x_A`, `Y₀` are integral, every coefficient of
`sheetExp x_A Y₀ b − tᴷ` has norm `< 1`.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

lemma norm_natCast_le_one' (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (m : ℤ)
  simpa using this

lemma mul_le_one_of {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (_hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

lemma coeff_comp_X_add_C_eq (q : ℚ[X]) (a : ℚ) (k : ℕ) :
    (q.comp (X + Polynomial.C a)).coeff k =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (a ^ (i - k) * (i.choose k : ℚ)) := by
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]

/-- A polynomial with small coefficients stays small after `x ↦ x_A + t`. -/
lemma shHom_small (q : ℚ[X]) (hq : ∀ i, ‖((q.coeff i : ℚ) : ℚ_[p])‖ < 1) (a : ℚ)
    (ha : ‖((a : ℚ) : ℚ_[p])‖ ≤ 1) (k : ℕ) : ‖PowerSeries.coeff k (shHom (p := p) a q)‖ < 1 := by
  rw [coeff_shHom, coeff_comp_X_add_C_eq, Rat.cast_sum]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [Rat.cast_mul, norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (hq i)
  rw [Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow, Rat.cast_natCast]
  exact mul_le_one_of (by positivity) (pow_le_one₀ (norm_nonneg _) ha) (norm_nonneg _)
    (norm_natCast_le_one' _)

lemma shHom_int (q : ℚ[X]) (hq : ∀ i, ‖((q.coeff i : ℚ) : ℚ_[p])‖ ≤ 1) (a : ℚ)
    (ha : ‖((a : ℚ) : ℚ_[p])‖ ≤ 1) : IntPS (shHom (p := p) a q) := fun k => by
  rw [coeff_shHom, coeff_comp_X_add_C_eq, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Rat.cast_mul, norm_mul, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow, Rat.cast_natCast]
  exact mul_le_one_of (norm_nonneg _) (hq i) (mul_nonneg (by positivity) (norm_nonneg _))
    (mul_le_one_of (by positivity) (pow_le_one₀ (norm_nonneg _) ha) (norm_nonneg _)
      (norm_natCast_le_one' _))

/-- Small times integral is small. -/
lemma small_mul_int (F G : PowerSeries ℚ_[p]) (hF : ∀ k, ‖PowerSeries.coeff k F‖ < 1) (hG : IntPS G)
    (k : ℕ) : ‖PowerSeries.coeff k (F * G)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun ab _ => ?_
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hG _)) (hF _)

/-- **`ψ₀ ≡ tᴷ (mod p)`.** -/
theorem sheet_sub_small {n : ℕ} (xA : ℚ) (hxA : ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1) (Y₀ : PowerSeries ℚ_[p])
    (hY₀ : IntPS Y₀) (b : Fin n → ℚ[X]) (K : ℕ)
    (h0 : ∀ j : Fin n, (j : ℕ) = 0 → ∀ i,
      pZero p ((b j - (X - Polynomial.C xA) ^ K).coeff i) = true)
    (h1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, pZero p ((b j).coeff i) = true) (hn : 0 < n) (k : ℕ) :
    ‖PowerSeries.coeff k (sheetExp xA Y₀ b - PowerSeries.X ^ K)‖ < 1 := by
  classical
  set j0 : Fin n := ⟨0, hn⟩
  set b' : Fin n → ℚ[X] := fun j => b j - if (j : ℕ) = 0 then (X - Polynomial.C xA) ^ K else 0
  have hX : shHom (p := p) xA ((X - Polynomial.C xA) ^ K) = PowerSeries.X ^ K := by
    rw [map_pow, shHom_X_sub_C]
  have hsplit : sheetExp xA Y₀ b - PowerSeries.X ^ K =
      ∑ j : Fin n, shHom (p := p) xA (b' j) * Y₀ ^ (j : ℕ) := by
    show (∑ j : Fin n, shHom (p := p) xA (b j) * Y₀ ^ (j : ℕ)) - PowerSeries.X ^ K = _
    simp only [b', map_sub, apply_ite (shHom (p := p) xA), map_zero, hX, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single j0 (fun j _ hj => by
      simp only [show ¬ ((j : ℕ) = 0) from fun h => hj (Fin.ext h), ite_false]) (by simp)]
    simp [j0]
  rw [hsplit, map_sum]
  refine norm_sum_lt_one _ _ fun j _ => small_mul_int _ _ (fun k => shHom_small _ (fun i => ?_) _ hxA k)
    (hY₀.pow _) k
  by_cases hj : (j : ℕ) = 0
  · simp only [b', hj, ↓reduceIte]
    exact norm_lt_one_of_pZero' _ (h0 j hj i)
  · simp only [b', hj, ↓reduceIte, sub_zero]
    exact norm_lt_one_of_pZero' _ (h1 j hj i)

end Risch.G5
