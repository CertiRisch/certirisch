import Risch.JacK.KernelCore

/-!
# ADR 0027 K5 (Step 7): from surjectivity mod `p` to T6's rank hypothesis

`hrank_of_surj`: if the column map is onto mod `p` (every unit vector is hit, mod `p`, by an
integral combination of the rows), then T6's `hrank` holds. Lemma R supplies the surjectivity
through T5 (`rank_hermite`) and the per-disc triangular changes of basis.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

/-- **From surjectivity mod `p` to T6's `hrank`.** If for every column `col₀` some integral
combination `h` of the rows (`Σ_j h_j c(col, j)`) is `≡ δ(col, col₀)` mod `p` (the column map
`H⁰(Ω¹) → F̄_p^m` is onto, Lemma R), then every integral `x` with a unit entry has a row `j` with
`‖Σ_col κ c x‖ = 1`. -/
theorem hrank_of_surj {C : Type*} [Fintype C] [DecidableEq C] {g : ℕ} (κ : C → ℚ_[p])
    (hκ : ∀ col, ‖κ col‖ = 1) (c : C → Fin g → ℚ_[p]) (hc : ∀ col j, ‖c col j‖ ≤ 1)
    (hsurj : ∀ col₀, ∃ h : Fin g → ℚ_[p], (∀ j, ‖h j‖ ≤ 1) ∧
      ∀ col, ‖∑ j, h j * c col j - if col = col₀ then 1 else 0‖ < 1) :
    ∀ x : C → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, κ col * c col j * x col‖ = 1 := by
  intro x hx ⟨col₀, hx0⟩
  obtain ⟨h, hh, hδ⟩ := hsurj col₀
  have hle : ∀ j, ‖∑ col, κ col * c col j * x col‖ ≤ 1 := fun j =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun col _ => by
      rw [norm_mul, norm_mul, hκ, one_mul]
      exact mul_le_one₀ (hc _ _) (norm_nonneg _) (hx _)
  by_contra hne
  push Not at hne
  have hlt : ∀ j, ‖∑ col, κ col * c col j * x col‖ < 1 := fun j => lt_of_le_of_ne (hle j) (hne j)
  -- `Σ_j h_j (Σ_col κ c x) = Σ_col κ x (Σ_j h_j c)`
  have hswap : ∑ j, h j * ∑ col, κ col * c col j * x col =
      ∑ col, κ col * x col * ∑ j, h j * c col j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun j _ => by ring
  have hL : ‖∑ j, h j * ∑ col, κ col * c col j * x col‖ < 1 := by
    rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.univ) Finset.univ_nonempty (fun j => h j * ∑ col, κ col * c col j * x col)
    refine lt_of_le_of_lt hj ?_
    rw [norm_mul]
    calc ‖h j‖ * _ ≤ 1 * ‖∑ col, κ col * c col j * x col‖ :=
          mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hlt j
  -- the right side is `κ col₀ x col₀ + (small)`
  have hR : ‖∑ col, κ col * x col * ∑ j, h j * c col j - κ col₀ * x col₀‖ < 1 := by
    have e : ∑ col, κ col * x col * ∑ j, h j * c col j - κ col₀ * x col₀ =
        ∑ col, κ col * x col * (∑ j, h j * c col j - if col = col₀ then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    obtain ⟨col, -, hcol⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.univ) ⟨col₀, Finset.mem_univ _⟩
      (fun col => κ col * x col * (∑ j, h j * c col j - if col = col₀ then 1 else 0))
    refine lt_of_le_of_lt hcol ?_
    rw [norm_mul, norm_mul, hκ, one_mul]
    calc ‖x col‖ * _ ≤ 1 * ‖∑ j, h j * c col j - if col = col₀ then 1 else 0‖ :=
          mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hδ col
  have h1 : ‖κ col₀ * x col₀‖ = 1 := by rw [norm_mul, hκ, hx0, one_mul]
  rw [hswap] at hL
  have := IsUltrametricDist.norm_add_le_max (∑ col, κ col * x col * ∑ j, h j * c col j)
    (-(∑ col, κ col * x col * ∑ j, h j * c col j - κ col₀ * x col₀))
  rw [norm_neg, show ∑ col, κ col * x col * ∑ j, h j * c col j +
    -(∑ col, κ col * x col * ∑ j, h j * c col j - κ col₀ * x col₀) = κ col₀ * x col₀ by ring,
    h1] at this
  exact absurd this (not_le.2 (max_lt hL hR))

end Risch.JacK
