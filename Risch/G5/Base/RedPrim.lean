import Risch.G5.Base.RedFibre

/-! Moved verbatim from `Risch.G5.RedPrim` (ADR 0058 part A S2, pure moves, as debt 21 S4): orders do not
see a nonzero constant factor (over any field), which the generic `Risch.G5.K` chain reuses, so that the
chain does not import a module whose ℚ proofs are wrappers. -/

namespace Risch.G5

open Polynomial

section Smul

variable {K : Type*} [Field K]

lemma mulMatG_smul (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (c : K) :
    mulMatG n F (fun k => C c * b k) = C c • mulMatG n F b := by
  ext i j
  simp only [mulMatG, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma nrmK_smul (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (c : K) :
    nrmK n F (fun k => C c * b k) = C (c ^ n) * nrmK n F b := by
  rw [nrmK, nrmK, mulMatK_eq, mulMatK_eq, mulMatG_smul, Matrix.det_smul, Fintype.card_fin, C_pow]

/-- **Orders do not see a nonzero constant factor.** -/
theorem ordK_smul (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (c : K) (hc : c ≠ 0) (P : PtK K) :
    ordK n F (fun k => C c * b k) P = ordK n F b P := by
  have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc
  have hCo : ∀ d : K, d ≠ 0 → (PowerSeries.C d).order = 0 := fun d hd =>
    PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hd]))
  have hord : ∀ φ : PowerSeries K, (PowerSeries.C c * φ).order = φ.order := fun φ => by
    rw [PowerSeries.order_mul, hCo c hc, zero_add]
  have hord' : ∀ φ : PowerSeries K, (PowerSeries.C (c ^ n) * φ).order = φ.order := fun φ => by
    rw [PowerSeries.order_mul, hCo _ hcn, zero_add]
  rcases P with _ | ⟨ξ, η⟩
  · rw [ordK, ordK, nrmK_smul]
    by_cases hN : nrmK n F b = 0
    · rw [if_pos (by rw [hN, mul_zero]), if_pos hN]
    · rw [if_neg (mul_ne_zero (C_ne_zero.2 hcn) hN), if_neg hN, natDegree_C_mul hcn]
  · simp only [ordK]
    split_ifs with hη
    · congr 1
      have : (∑ k : Fin n, shiftK (C c * b k) ξ * brK n F ξ η ^ (k : ℕ)) =
          PowerSeries.C c * ∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← shiftRH_apply, map_mul, shiftRH_apply, shiftRH_apply]
        simp [shiftK, mul_assoc]
      rw [this, hord]
    · congr 1
      rw [nrmK_smul, ← shiftRH_apply, map_mul, shiftRH_apply]
      have : shiftK (C (c ^ n)) ξ = PowerSeries.C (c ^ n) := by simp [shiftK]
      rw [this, hord']; rfl

end Smul

end Risch.G5
