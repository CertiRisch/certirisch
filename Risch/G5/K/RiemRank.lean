import Risch.G5.K.NilDisc
import Risch.JacK.Unram

/-!
# ADR 0058 part A S2: `leftInvPK` gives a trivial kernel mod `R` (G5 `RiemRank` over `K`)

`main`'s `ker_red_of_leftInvP` with the readings through `σ₀ : K →+* ℚ_[R.p]` at a service prime `R`
(`R.Realizes σ₀`). `main`'s `norm_alg_le_of_pInt` is K0-3's `norm_le_one_of_pIntσ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

/-- **`leftInvPK` gives a trivial kernel over the residue field.** -/
theorem ker_red_of_leftInvPσ (L M : List (List K)) (d : ℕ) (h : leftInvPK R L M d = true)
    (v : Fin d → 𝓀[𝕂])
    (hv : ∀ j : Fin M.length, ∑ k : Fin d, Risch.JacK.rd (embσ σ₀ (sgetK M[j] k)) * v k = 0) :
    v = 0 := by
  classical
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hLlen, hL⟩, hM⟩, hLM⟩ := h
  have hMint : ∀ (j : Fin M.length) (k : ℕ), pIntK R (sgetK M[j] k) = true := by
    intro j k
    unfold sgetK
    by_cases hk : k < M[j].length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hM _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact (hR.isInt_iff 0).2 (by simp)
  funext a
  have hLa : (L.getD a []).length = M.length ∧ ∀ q ∈ L.getD a [], pIntK R q = true := by
    have hal : (a : ℕ) < L.length := by rw [hLlen]; exact a.2
    rw [List.getD_eq_getElem _ _ hal]
    exact hL _ (List.getElem_mem _)
  set La := L.getD a [] with hLadef
  have hLaint : ∀ j : Fin M.length, pIntK R (sgetK La j) = true := by
    intro j
    unfold sgetK
    rw [List.getD_eq_getElem _ _ (by rw [hLa.1]; exact j.2)]
    exact hLa.2 _ (List.getElem_mem _)
  set S : ℕ → K := fun b => ((La.zip M).map fun lr => lr.1 * sgetK lr.2 b).sum with hSdef
  have hzip : ∀ b : ℕ, S b = ∑ j : Fin M.length, sgetK La j * sgetK M[j] b := by
    intro b
    show ((La.zip M).map fun lr => lr.1 * sgetK lr.2 b).sum = _
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hLa.1]
    · intro i h1 h2
      simp only [List.length_map, List.length_zip] at h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      congr 1
      unfold sgetK
      rw [List.getD_eq_getElem _ _ (by omega)]
  -- the reductions: `Σ_j L̄_{aj} M̄_{jb} = δ_{ab}`
  set rq : K → 𝓀[𝕂] := fun q => Risch.JacK.rd (embσ σ₀ q)
  have hS : ∀ b : Fin d, ∑ j : Fin M.length, rq (sgetK La j) * rq (sgetK M[j] b) =
      if (a : ℕ) = b then 1 else 0 := by
    intro b
    have hz := hLM a (List.mem_range.2 a.2) b (List.mem_range.2 b.2)
    have hlt := norm_lt_one_of_pZeroσ R hR _ hz
    have hint : ∀ j : Fin M.length, ‖embσ σ₀ (sgetK La j * sgetK M[j] b)‖ ≤ 1 := fun j => by
      rw [map_mul, norm_mul]
      exact (mul_le_mul (norm_le_one_of_pIntσ R hR _ (hLaint j)) (norm_le_one_of_pIntσ R hR _ (hMint j b))
        (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hSint : ‖embσ σ₀ (S b)‖ ≤ 1 := by
      rw [hzip, map_sum]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => hint j
    have hδ : ‖embσ σ₀ (if (a : ℕ) = b then 1 else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    have h0 : Risch.JacK.rd (embσ σ₀ (S b - if (a : ℕ) = b then 1 else 0)) = 0 :=
      (Risch.JacK.rd_eq_zero_iff (le_of_lt hlt)).2 hlt
    rw [map_sub, Risch.JacK.rd_sub hSint hδ, sub_eq_zero, hzip, map_sum,
      Risch.JacK.Unram.Gen.rd_finset_sum _ _ fun j _ => hint j] at h0
    simp only [map_mul] at h0
    rw [Finset.sum_congr rfl fun j _ => Risch.JacK.rd_mul (norm_le_one_of_pIntσ R hR _ (hLaint j))
      (norm_le_one_of_pIntσ R hR _ (hMint j b))] at h0
    rw [h0]
    split_ifs <;> simp [Risch.JacK.rd_one, Risch.JacK.rd_eq_zero_iff]
  -- `v_a = Σ_j L̄_{aj}·(M̄·v)_j = 0`
  have : v a = ∑ j : Fin M.length, rq (sgetK La j) *
      ∑ k : Fin d, rq (sgetK M[j] k) * v k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hS, ite_mul, one_mul, zero_mul, Fin.val_inj]
    rw [Finset.sum_ite_eq]; simp
  rw [this, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [show (∑ k : Fin d, rq (sgetK M[j] k) * v k) = 0 from hv j,
    mul_zero]

end Risch.G5.K
