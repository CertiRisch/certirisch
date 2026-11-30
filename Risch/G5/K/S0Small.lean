import Risch.G5.K.S1Prep
import Risch.G5.K.ResStep
import Risch.G5.K.TaylorRowSpec
import Risch.G5.K.RankLeftInv
import Risch.G5.Base.S0Small

/-!
# K0-3 step 5: ADR 0038 S1, part 3 over `K`: `ψ₀ ≡ tᴷ (mod p)` on sheet `0`

`sheet_sub_smallσ`: `main`'s `sheet_sub_small` at the service prime `R`, `algebraMap ℚ ℚ_[p]` replaced
by `σ₀` with `R.Realizes σ₀` (class σ (kind 1)); `shHom_smallσ`, `shHom_intσ`, `coeff_comp_X_add_C_eqK`.
`norm_natCast_le_one'`, `mul_le_one_of`, `small_mul_int` (over `ℚ_p`) are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly
open Risch.G5 (IntPS norm_sum_lt_one norm_natCast_le_one' mul_le_one_of small_mul_int)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma coeff_comp_X_add_C_eqK (q : K[X]) (a : K) (k : ℕ) :
    (q.comp (X + Polynomial.C a)).coeff k =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (a ^ (i - k) * (i.choose k : K)) := by
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]

section Emb

variable {p : ℕ} [Fact p.Prime]

/-- A polynomial with small coefficients stays small after `x ↦ x_A + t`. -/
lemma shHom_smallσ (σ₀ : K →+* ℚ_[p]) (q : K[X]) (hq : ∀ i, ‖σ₀ (q.coeff i)‖ < 1) (a : K)
    (ha : ‖σ₀ a‖ ≤ 1) (k : ℕ) : ‖PowerSeries.coeff k (shHomσ σ₀ a q)‖ < 1 := by
  rw [coeff_shHomσ, coeff_comp_X_add_C_eqK, map_sum]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [map_mul, norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (hq i)
  rw [map_mul, norm_mul, map_pow, norm_pow, map_natCast]
  exact mul_le_one_of (by positivity) (pow_le_one₀ (norm_nonneg _) ha) (norm_nonneg _)
    (norm_natCast_le_one' _)

lemma shHom_intσ (σ₀ : K →+* ℚ_[p]) (q : K[X]) (hq : ∀ i, ‖σ₀ (q.coeff i)‖ ≤ 1) (a : K)
    (ha : ‖σ₀ a‖ ≤ 1) : IntPS (shHomσ σ₀ a q) := fun k => by
  rw [coeff_shHomσ, coeff_comp_X_add_C_eqK, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [map_mul, norm_mul, map_mul, norm_mul, map_pow, norm_pow, map_natCast]
  exact mul_le_one_of (norm_nonneg _) (hq i) (mul_nonneg (by positivity) (norm_nonneg _))
    (mul_le_one_of (by positivity) (pow_le_one₀ (norm_nonneg _) ha) (norm_nonneg _)
      (norm_natCast_le_one' _))

end Emb

/-- **`ψ₀ ≡ tᴷ (mod p)`.** -/
theorem sheet_sub_smallσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) {n : ℕ} (xA : K) (hxA : ‖σ₀ xA‖ ≤ 1) (Y₀ : PowerSeries ℚ_[R.p])
    (hY₀ : IntPS Y₀) (b : Fin n → K[X]) (Kc : ℕ)
    (h0 : ∀ j : Fin n, (j : ℕ) = 0 → ∀ i,
      pZeroK R ((b j - (X - Polynomial.C xA) ^ Kc).coeff i) = true)
    (h1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, pZeroK R ((b j).coeff i) = true) (hn : 0 < n) (k : ℕ) :
    ‖PowerSeries.coeff k (sheetExpσ σ₀ xA Y₀ b - PowerSeries.X ^ Kc)‖ < 1 := by
  classical
  set j0 : Fin n := ⟨0, hn⟩
  set b' : Fin n → K[X] := fun j => b j - if (j : ℕ) = 0 then (X - Polynomial.C xA) ^ Kc else 0
  have hX : shHomσ σ₀ xA ((X - Polynomial.C xA) ^ Kc) = PowerSeries.X ^ Kc := by
    rw [map_pow, shHomσ_X_sub_C]
  have hsplit : sheetExpσ σ₀ xA Y₀ b - PowerSeries.X ^ Kc =
      ∑ j : Fin n, shHomσ σ₀ xA (b' j) * Y₀ ^ (j : ℕ) := by
    show (∑ j : Fin n, shHomσ σ₀ xA (b j) * Y₀ ^ (j : ℕ)) - PowerSeries.X ^ Kc = _
    simp only [b', map_sub, apply_ite (shHomσ σ₀ xA), map_zero, hX, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single j0 (fun j _ hj => by
      simp only [show ¬ ((j : ℕ) = 0) from fun h => hj (Fin.ext h), ite_false]) (by simp)]
    simp [j0]
  rw [hsplit, map_sum]
  refine norm_sum_lt_one _ _ fun j _ =>
    small_mul_int _ _ (fun k => shHom_smallσ σ₀ _ (fun i => ?_) _ hxA k) (hY₀.pow _) k
  by_cases hj : (j : ℕ) = 0
  · simp only [b', hj, ↓reduceIte]
    exact norm_lt_one_of_pZero'σ R hR _ (h0 j hj i)
  · simp only [b', hj, ↓reduceIte, sub_zero]
    exact norm_lt_one_of_pZero'σ R hR _ (h1 j hj i)

end Risch.G5.K
