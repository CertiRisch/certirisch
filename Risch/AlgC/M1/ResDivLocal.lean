import Risch.AlgC.M1.ResDivSupp
import Risch.AlgC.M1.ResFin

/-!
# ADR 0054 stage M1e: constant coefficients of polynomial expressions in Laurent series (M1-S19)

For `s` of order `≥ 0`, `r(s)` (coefficients through `ℚ → K → K⸨t⸩`) has order `≥ 0` and constant
coefficient `r(s₀)` (`coeff_zero_eval₂`).
-/

namespace Risch.AlgC.M1

open Risch Polynomial HahnSeries

variable {K : Type} [Field K] {R₀ : Type} [CommSemiring R₀]

lemma coeff_zero_eval₂ (i : R₀ →+* K) (s : LaurentSeries K) (hs : (0 : WithTop ℤ) ≤ s.orderTop) (r : R₀[X]) :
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

namespace Risch.AlgC.M1

open Risch Polynomial HahnSeries

variable {K : Type} [Field K]

/-- **A simple root:** if `Q(α) = 0`, `Q` separable, `s = α + (order e)`, then `Q(s)` has order `e`. -/
lemma orderTop_eval_simple (Q : K[X]) (hQ : Q.Separable) (s : LaurentSeries K)
    (hs : (0 : WithTop ℤ) ≤ s.orderTop) (hα : Q.eval (s.coeff 0) = 0) :
    (Q.eval₂ (HahnSeries.C (Γ := ℤ) (R := K)) s).orderTop =
      (s - HahnSeries.C (Γ := ℤ) (R := K) (s.coeff 0)).orderTop := by
  set α := s.coeff 0
  set h := Q /ₘ (X - Polynomial.C α)
  have hfac : (X - Polynomial.C α) * h = Q := (mul_divByMonic_eq_iff_isRoot).2 hα
  have hh : h.eval α ≠ 0 := by
    intro h0
    have hd := hQ.aeval_derivative_ne_zero (x := α) (by rw [Polynomial.coe_aeval_eq_eval]; exact hα)
    apply hd
    rw [Polynomial.coe_aeval_eq_eval, ← hfac, derivative_mul]
    simp [h0]
  have hev : Q.eval₂ (HahnSeries.C (Γ := ℤ) (R := K)) s =
      (s - HahnSeries.C (Γ := ℤ) (R := K) α) * h.eval₂ (HahnSeries.C (Γ := ℤ) (R := K)) s := by
    rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
  obtain ⟨h0, h1⟩ := coeff_zero_eval₂ (RingHom.id K) s hs h
  rw [RingHom.comp_id] at h0 h1
  rw [eval₂_id] at h1
  have hz : (h.eval₂ (HahnSeries.C (Γ := ℤ) (R := K)) s).orderTop = 0 := by
    refine le_antisymm ?_ h0
    exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [h1]; exact hh)
  rw [hev, HahnSeries.orderTop_mul, hz, add_zero]

end Risch.AlgC.M1
