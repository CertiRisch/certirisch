import Risch.G5.TaylorRowSpec

/-!
# ADR 0038 P7, part 3: the rank from `leftInvP`

`rank_of_leftInvP`: if `L·M ≡ I_K (mod p)` (`leftInvP`), every `p`-integral `x ∈ ℚ_pᴷ` with a unit
entry has `M·x` with a unit entry (otherwise `x ≡ L·M·x ≡ 0`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_le_inv_of_lt_one (z : ℚ_[p]) (h : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one z 0).1 (by simpa using h)
  simpa using this

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i hi => norm_le_inv_of_lt_one _ (h i hi)) hp1

lemma norm_rat_lt_one_of_pZero (q : ℚ) (h : pZero p q = true) : ‖((q : ℚ) : ℚ_[p])‖ < 1 :=
  norm_lt_one_of_pZero' q h

/-- **The rank from `leftInvP`.** -/
theorem rank_of_leftInvP (L M : List (List ℚ)) (K : ℕ) (h : leftInvP p L M K = true)
    (x : Fin K → ℚ_[p]) (hx : ∀ k, ‖x k‖ ≤ 1) (hxu : ∃ k, ‖x k‖ = 1) :
    ∃ j : Fin M.length, ‖∑ k : Fin K, ((sget M[j] k : ℚ) : ℚ_[p]) * x k‖ = 1 := by
  classical
  simp only [leftInvP, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hLlen, hL⟩, hM⟩, hLM⟩ := h
  have hMint : ∀ (j : Fin M.length) (k : ℕ), ‖((sget M[j] k : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro j k
    unfold sget
    by_cases hk : k < M[j].length
    · rw [List.getD_eq_getElem _ _ hk]
      exact norm_rat_le_one_of_pInt _ (hM _ (List.getElem_mem _) _ (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  set v : Fin M.length → ℚ_[p] := fun j => ∑ k : Fin K, ((sget M[j] k : ℚ) : ℚ_[p]) * x k with hv
  have hv1 : ∀ j, ‖v j‖ ≤ 1 := fun j =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
      rw [norm_mul]
      calc ‖((sget M[j] k : ℚ) : ℚ_[p])‖ * ‖x k‖ ≤ 1 * 1 :=
            mul_le_mul (hMint j k) (hx k) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  by_contra hne
  push Not at hne
  have hvlt : ∀ j, ‖v j‖ < 1 := fun j => lt_of_le_of_ne (hv1 j) (hne j)
  -- every `x_a` is small
  obtain ⟨a, ha⟩ := hxu
  have hLa : (L.getD a []).length = M.length ∧ ∀ q ∈ L.getD a [], pInt p q = true := by
    have hal : (a : ℕ) < L.length := by rw [hLlen]; exact a.2
    rw [List.getD_eq_getElem _ _ hal]
    exact hL _ (List.getElem_mem _)
  set La := L.getD a [] with hLadef
  have hLaint : ∀ j : Fin M.length, ‖((sget La j : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro j
    unfold sget
    rw [List.getD_eq_getElem _ _ (by rw [hLa.1]; exact j.2)]
    exact norm_rat_le_one_of_pInt _ (hLa.2 _ (List.getElem_mem _))
  -- `Σ_j L_{aj} v_j = Σ_k (LM)_{ak} x_k`
  set S : ℕ → ℚ := fun b => ((La.zip M).map fun lr => lr.1 * sget lr.2 b).sum with hSdef
  have hzip : ∀ b : ℕ, S b = ∑ j : Fin M.length, sget La j * sget M[j] b := by
    intro b
    show ((La.zip M).map fun lr => lr.1 * sget lr.2 b).sum = _
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hLa.1]
    · intro i h1 h2
      simp only [List.length_map, List.length_zip] at h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      congr 1
      unfold sget
      rw [List.getD_eq_getElem _ _ (by omega)]
  have hkey : ∑ j : Fin M.length, ((sget La j : ℚ) : ℚ_[p]) * v j =
      ∑ k : Fin K, ((S k : ℚ) : ℚ_[p]) * x k := by
    simp only [hv, Finset.mul_sum, hzip, Rat.cast_sum, Finset.sum_mul, Rat.cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  set e : ℕ → ℚ := fun b => S b - if (a : ℕ) = b then 1 else 0 with hedef
  have hsmall : ∀ k : Fin K, ‖((e k : ℚ) : ℚ_[p]) * x k‖ < 1 := by
    intro k
    have h1 := norm_rat_lt_one_of_pZero (p := p) _
      (hLM a (List.mem_range.2 a.2) k (List.mem_range.2 k.2))
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hx k)) h1
  have hxa : x a = ∑ j : Fin M.length, ((sget La j : ℚ) : ℚ_[p]) * v j -
      ∑ k : Fin K, ((e k : ℚ) : ℚ_[p]) * x k := by
    rw [hkey, ← Finset.sum_sub_distrib]
    simp only [hedef, Rat.cast_sub, sub_mul, sub_sub_cancel]
    simp only [Fin.val_inj, apply_ite (fun q : ℚ => ((q : ℚ) : ℚ_[p])), Rat.cast_one, Rat.cast_zero,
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

end Risch.G5
