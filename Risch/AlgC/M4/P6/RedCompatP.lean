import Risch.AlgC.M4.P6.RedModelP
import Risch.AlgC.M3.RedCompat3
import Risch.AlgC.M4.C2

/-!
# ADR 0062 P6-S3 (§2.27.3 B): P's infinity datum is compatible with reduction

`redBP F`: the coefficientwise reduction of `F ∈ 𝕂[X][X]` (`redP` on each `y`-coefficient).
`infDatumP_redCompat`: for `F` with `p`-integral coefficients, `(infDatumP n F).RedCompat (infDatumP n (redBP F))`:
`a = b = e = 1` on both sides, and `R = F_n(1, ·)` is integral and reduces to `F̄_n(1, ·)`.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Valued Risch.JacK Risch.AlgC.M3 Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- The coefficientwise reduction of a bivariate polynomial. -/
noncomputable def redBP (F : 𝕂[X][X]) : 𝓀[𝕂][X][X] := ∑ i ∈ F.support, monomial i (redP (F.coeff i))

lemma redP_zero' : redP (0 : 𝕂[X]) = 0 := by
  ext k; rw [coeff_redP, coeff_zero, coeff_zero]
  exact (rd_eq_zero_iff (by simp)).2 (by simp)

lemma coeff_redBP (F : 𝕂[X][X]) (i : ℕ) : (redBP F).coeff i = redP (F.coeff i) := by
  classical
  rw [redBP, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hi : i ∈ F.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h => absurd hi h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b hb => if_neg fun (h : b = i) => hi (h ▸ hb), notMem_support_iff.1 hi,
      redP_zero']

/-- **P6-S3.** -/
theorem infDatumP_redCompat (n : ℕ) (F : 𝕂[X][X]) (hint : ∀ i, IntPoly (F.coeff i)) :
    (infDatumP n F).RedCompat (infDatumP n (redBP F)) := by
  refine ⟨rfl, rfl, rfl, fun j => ?_, ?_⟩
  · show ‖(topF n F).coeff j‖ ≤ 1
    rw [coeff_topF_le]
    split_ifs
    · exact hint _ _
    · simp
  · show redP (topF n F) = topF n (redBP F)
    ext j
    rw [coeff_redP, coeff_topF_le, coeff_topF_le]
    split_ifs
    · rw [coeff_redBP, coeff_redP]
    · exact (rd_eq_zero_iff (by simp)).2 (by simp)

end Risch.AlgC.M4.P6
