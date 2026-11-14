import Risch.JacK.Pattern
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished

/-!
# ADR 0027 K3 (M-1): where the roots of `ℤ_p`-polynomials lie in `ℚ̄_p`

A distinguished polynomial over `ℤ_p` (monic, lower coefficients in `(p)`) has all its roots in the
open unit disc of `𝕂 = ℚ̄_p` (`norm_lt_one_of_root_dist`); a polynomial with a unit constant
coefficient has none there (`one_le_norm_of_root_unit`). With Weierstrass preparation
(`P = Z·h`, `Z` distinguished, `h` a unit), the roots of `P` in the open disc are `Z`'s.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma norm_algebraMap_zp (z : ℤ_[p]) : ‖algebraMap ℤ_[p] 𝕂 z‖ = ‖z‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, norm_algebraMap']
  rfl

lemma norm_coeff_lt_of_mem_max {z : ℤ_[p]} (hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    ‖algebraMap ℤ_[p] 𝕂 z‖ < 1 := by
  rw [norm_algebraMap_zp]
  exact (PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hz))

/-- **Roots of a distinguished polynomial lie in the open unit disc.** -/
theorem norm_lt_one_of_root_dist {Z : ℤ_[p][X]}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {β : 𝕂}
    (hβ : (Z.map (algebraMap ℤ_[p] 𝕂)).eval β = 0) : ‖β‖ < 1 := by
  by_contra hge
  push Not at hge
  set k := Z.natDegree
  have hev : (Z.map (algebraMap ℤ_[p] 𝕂)).eval β =
      β ^ k + ∑ i ∈ Finset.range k, algebraMap ℤ_[p] 𝕂 (Z.coeff i) * β ^ i := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, hZ.monic.coeff_natDegree, map_one,
      one_mul, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range k, algebraMap ℤ_[p] 𝕂 (Z.coeff i) * β ^ i‖ < ‖β ^ k‖ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range k) ⟨0, Finset.mem_range.2 hk⟩
      (fun i => algebraMap ℤ_[p] 𝕂 (Z.coeff i) * β ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    have h1 := norm_coeff_lt_of_mem_max (hZ.mem (Finset.mem_range.1 hi))
    have hk0 : 0 < ‖β‖ ^ k := pow_pos (by linarith) _
    calc ‖algebraMap ℤ_[p] 𝕂 (Z.coeff i)‖ * ‖β‖ ^ i
        ≤ ‖algebraMap ℤ_[p] 𝕂 (Z.coeff i)‖ * ‖β‖ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (Finset.mem_range.1 hi).le)
            (norm_nonneg _)
      _ < 1 * ‖β‖ ^ k := mul_lt_mul_of_pos_right h1 hk0
      _ = ‖β‖ ^ k := one_mul _
  have hβk : ‖β ^ k‖ ≠ 0 := by
    rw [norm_pow]; exact pow_ne_zero _ (by linarith)
  have heq : ‖(Z.map (algebraMap ℤ_[p] 𝕂)).eval β‖ = ‖β ^ k‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero] at heq
  exact hβk heq.symm

/-- **A unit constant coefficient keeps the roots out of the open unit disc.** -/
theorem one_le_norm_of_root_unit {h : ℤ_[p][X]} (h0 : IsUnit (h.coeff 0)) {β : 𝕂}
    (hβ : (h.map (algebraMap ℤ_[p] 𝕂)).eval β = 0) : 1 ≤ ‖β‖ := by
  by_contra hlt
  push Not at hlt
  have hu : ‖algebraMap ℤ_[p] 𝕂 (h.coeff 0)‖ = 1 := by
    rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 h0
  set n := h.natDegree
  have hev : (h.map (algebraMap ℤ_[p] 𝕂)).eval β = algebraMap ℤ_[p] 𝕂 (h.coeff 0) +
      ∑ i ∈ Finset.range n, algebraMap ℤ_[p] 𝕂 (h.coeff (i + 1)) * β ^ (i + 1) := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range n, algebraMap ℤ_[p] 𝕂 (h.coeff (i + 1)) * β ^ (i + 1)‖ <
      ‖algebraMap ℤ_[p] 𝕂 (h.coeff 0)‖ := by
    rw [hu]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖β‖) (norm_nonneg _) fun i _ => ?_) hlt
    rw [norm_mul, norm_pow, norm_algebraMap_zp]
    calc ‖h.coeff (i + 1)‖ * ‖β‖ ^ (i + 1) ≤ 1 * ‖β‖ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
      _ ≤ ‖β‖ := by
          rw [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
  have heq : ‖(h.map (algebraMap ℤ_[p] 𝕂)).eval β‖ = ‖algebraMap ℤ_[p] 𝕂 (h.coeff 0)‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero, hu] at heq
  exact zero_ne_one heq

end Risch.JacK
