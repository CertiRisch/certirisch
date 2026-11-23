import Risch.AlgC.M1.ResDivSupp
import Risch.AlgC.M1.ResFin

/-!
# ADR 0054 stage M1e: constant coefficients of polynomial expressions in Laurent series (M1-S19)

For `s` of order `≥ 0`, `r(s)` (coefficients through `ℚ → K → K⸨t⸩`) has order `≥ 0` and constant
coefficient `r(s₀)` (`coeff_zero_eval₂`).
-/

namespace Risch.AlgC.M1

open Risch Polynomial HahnSeries

variable {K : Type} [Field K]

lemma coeff_zero_eval₂ (i : ℚ →+* K) (s : LaurentSeries K) (hs : (0 : WithTop ℤ) ≤ s.orderTop) (r : ℚ[X]) :
    (0 : WithTop ℤ) ≤ (r.eval₂ ((HahnSeries.C (Γ := ℤ) (R := K)).comp i) s).orderTop ∧
      (r.eval₂ ((HahnSeries.C (Γ := ℤ) (R := K)).comp i) s).coeff 0 = r.eval₂ i (s.coeff 0) := by
  induction r using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C, RingHom.comp_apply]
    refine ⟨?_, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
    by_cases ha : i a = 0
    · rw [ha, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.C_apply, HahnSeries.orderTop_single ha]; rfl
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, HahnSeries.coeff_add, hp.2, hq.2]
    exact ⟨le_trans (le_min hp.1 hq.1) HahnSeries.min_orderTop_le_orderTop_add, rfl⟩
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X]
    exact ⟨nonneg_mul h.1 hs, by rw [coeff_zero_mul h.1 hs, h.2]⟩

end Risch.AlgC.M1
