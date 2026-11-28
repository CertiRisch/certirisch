import Risch.G5.K.TaylorRowSpec
import Risch.G5.Base.RankLeftInv

/-!
# K0-3 step 5: ADR 0038 P7, part 3 over `K`: the rank from `leftInvPK`

`rank_of_leftInvPσ`: `main`'s `rank_of_leftInvP` at the service prime `R`, the entries read in
`ℚ_p` through `σ₀` with `R.Realizes σ₀` (class σ (kind 1)). `norm_le_inv_of_lt_one`, `norm_sum_lt_one`
(over `ℚ_p`) are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial
open Risch.G5 (norm_sum_lt_one)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

/-- **The rank from `leftInvPK`.** -/
lemma norm_rat_lt_one_of_pZeroσ (hR : R.Realizes σ₀) (q : K) (h : pZeroK R q = true) : ‖σ₀ q‖ < 1 :=
  norm_lt_one_of_pZero'σ R hR q h

theorem rank_of_leftInvPσ (hR : R.Realizes σ₀) (L M : List (List K)) (Kc : ℕ)
    (h : leftInvPK R L M Kc = true)
    (x : Fin Kc → ℚ_[R.p]) (hx : ∀ k, ‖x k‖ ≤ 1) (hxu : ∃ k, ‖x k‖ = 1) :
    ∃ j : Fin M.length, ‖∑ k : Fin Kc, σ₀ (sgetK M[j] k) * x k‖ = 1 := by
  classical
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hLlen, hL⟩, hM⟩, hLM⟩ := h
  have hMint : ∀ (j : Fin M.length) (k : ℕ), ‖σ₀ (sgetK M[j] k)‖ ≤ 1 := by
    intro j k
    unfold sgetK
    by_cases hk : k < M[j].length
    · rw [List.getD_eq_getElem _ _ hk]
      exact norm_rat_le_one_of_pIntσ R hR _ (hM _ (List.getElem_mem _) _ (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  set v : Fin M.length → ℚ_[R.p] := fun j => ∑ k : Fin Kc, σ₀ (sgetK M[j] k) * x k with hv
  have hv1 : ∀ j, ‖v j‖ ≤ 1 := fun j =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
      rw [norm_mul]
      calc ‖σ₀ (sgetK M[j] k)‖ * ‖x k‖ ≤ 1 * 1 :=
            mul_le_mul (hMint j k) (hx k) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  by_contra hne
  push Not at hne
  have hvlt : ∀ j, ‖v j‖ < 1 := fun j => lt_of_le_of_ne (hv1 j) (hne j)
  -- every `x_a` is small
  obtain ⟨a, ha⟩ := hxu
  have hLa : (L.getD a []).length = M.length ∧ ∀ q ∈ L.getD a [], pIntK R q = true := by
    have hal : (a : ℕ) < L.length := by rw [hLlen]; exact a.2
    rw [List.getD_eq_getElem _ _ hal]
    exact hL _ (List.getElem_mem _)
  set La := L.getD a [] with hLadef
  have hLaint : ∀ j : Fin M.length, ‖σ₀ (sgetK La j)‖ ≤ 1 := by
    intro j
    unfold sgetK
    rw [List.getD_eq_getElem _ _ (by rw [hLa.1]; exact j.2)]
    exact norm_rat_le_one_of_pIntσ R hR _ (hLa.2 _ (List.getElem_mem _))
  -- `Σ_j L_{aj} v_j = Σ_k (LM)_{ak} x_k`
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
  have hkey : ∑ j : Fin M.length, σ₀ (sgetK La j) * v j =
      ∑ k : Fin Kc, σ₀ (S k) * x k := by
    simp only [hv, Finset.mul_sum, hzip, map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  set e : ℕ → K := fun b => S b - if (a : ℕ) = b then 1 else 0 with hedef
  have hsmall : ∀ k : Fin Kc, ‖σ₀ (e k) * x k‖ < 1 := by
    intro k
    have h1 := norm_rat_lt_one_of_pZeroσ R hR _
      (hLM a (List.mem_range.2 a.2) k (List.mem_range.2 k.2))
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hx k)) h1
  have hxa : x a = ∑ j : Fin M.length, σ₀ (sgetK La j) * v j -
      ∑ k : Fin Kc, σ₀ (e k) * x k := by
    rw [hkey, ← Finset.sum_sub_distrib]
    simp only [hedef, map_sub, sub_mul, sub_sub_cancel]
    simp only [Fin.val_inj, apply_ite σ₀, map_one, map_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hlt : ‖x a‖ < 1 := by
    rw [hxa, sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact norm_sum_lt_one _ _ fun j _ => by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hLaint j)) (hvlt j)
    · rw [norm_neg]; exact norm_sum_lt_one _ _ fun k _ => hsmall k
  rw [ha] at hlt; exact lt_irrefl _ hlt

end Risch.G5.K
