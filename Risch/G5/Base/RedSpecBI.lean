import Risch.G5.Base.RedGood
import Risch.JacK.NewtonPoly

/-! Moved verbatim from `Risch.G5.RedSpecBI` (ADR 0058 part A S2, pure moves, as debt 21 S4): the
declarations over `𝕂` only that the generic `Risch.G5.K` chain reuses, so that the chain does not import a
module whose ℚ proofs are wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **The reduction of an integral polynomial** is a nonzero multiple of `finRed`. -/
theorem redP_eq_C_mul_finRed (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) :
    ∃ μ : 𝓀[𝕂], μ ≠ 0 ∧ redP Q = C μ * finRed Q := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl; apply h0; ext k
    rw [coeff_redP, coeff_zero, coeff_zero]
    exact (rd_eq_zero_iff (by rw [norm_zero]; exact zero_le_one)).2 (by rw [norm_zero]; exact zero_lt_one)
  set κ := Q.leadingCoeff
  have hκ : κ ≠ 0 := leadingCoeff_ne_zero.2 hQ0
  set U := C κ⁻¹ * Q
  have hU : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hκ)
  have hcoef : ∀ j, κ * U.coeff j = Q.coeff j := fun j => by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  set j0 := (redP Q).natDegree
  have hj0 : ‖κ * U.coeff j0‖ = 1 := by
    rw [hcoef]
    refine norm_eq_one_of_rd_ne_zero (hQ j0) ?_
    rw [← coeff_redP]; exact leadingCoeff_ne_zero.2 h0
  have habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1 := fun j hj => by
    rw [hcoef, ← rd_eq_zero_iff (hQ j), ← coeff_redP]
    exact coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨-, μ, hμ, hμc⟩ := newton_poly hU (κ := κ) (j0 := j0) (fun j => by rw [hcoef]; exact hQ j)
    hj0 habove
  have hroots : U.roots = Q.roots := roots_C_mul _ (inv_ne_zero hκ)
  have hfin : finRed U = finRed Q := by rw [finRed, finRed, finRoots, finRoots, hroots]
  refine ⟨μ, hμ, ?_⟩
  ext j
  rw [coeff_redP, coeff_C_mul, ← hfin, ← hμc, hcoef]

open Classical in
lemma rootMultiplicity_redP (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) (ξ : 𝓀[𝕂]) :
    (redP Q).rootMultiplicity ξ = ((finRoots Q).filter fun α => rd α = ξ).card := by
  classical
  obtain ⟨μ, hμ, hred⟩ := redP_eq_C_mul_finRed Q hQ h0
  rw [hred, ← count_roots, roots_C_mul _ hμ, finRed_roots, Multiset.count_map]
  congr 1
  exact Multiset.filter_congr fun α _ => eq_comm

lemma natDegree_redP (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) :
    (redP Q).natDegree = (finRoots Q).card := by
  obtain ⟨μ, hμ, hred⟩ := redP_eq_C_mul_finRed Q hQ h0
  rw [hred, natDegree_C_mul hμ, finRed_natDegree]

end Risch.G5
