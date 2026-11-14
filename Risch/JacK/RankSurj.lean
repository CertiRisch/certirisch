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

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma norm_lt_one_of_red_eq_zero {z : ℤ_[p]} (h : red z = 0) : ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at h
  exact h

/-- **From surjectivity over `F_p` to T6's `hsurj`.** Column functionals `φ col` over `ℤ_p` that reduce
to `φ̄ col` over `F_p`; if the `φ̄` are jointly onto from polynomials of degree `< g`, then every
column's unit vector is hit mod `p` by an integral combination of the rows `φ col (X^j)`. -/
theorem hsurj_of_red {Col : Type*} [Fintype Col] [DecidableEq Col] {g : ℕ}
    (φ : Col → ℤ_[p][X] →ₗ[ℤ_[p]] ℤ_[p]) (φbar : Col → (ZMod p)[X] → ZMod p)
    (hcompat : ∀ col h, red (φ col h) = φbar col (h.map red))
    (hsurj : ∀ v : Col → ZMod p, ∃ hb : (ZMod p)[X], hb.natDegree < g ∧ ∀ col, φbar col hb = v col) :
    ∀ col₀, ∃ h : Fin g → ℚ_[p], (∀ j, ‖h j‖ ≤ 1) ∧
      ∀ col, ‖∑ j : Fin g, h j * ((φ col (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]) -
        if col = col₀ then 1 else 0‖ < 1 := by
  intro col₀
  obtain ⟨hb, hdeg, hv⟩ := hsurj fun col => if col = col₀ then 1 else 0
  set lift : ZMod p → ℤ_[p] := fun a => ((a.val : ℕ) : ℤ_[p])
  have hlift : ∀ a, red (lift a) = a := fun a => by simp [lift]
  set H : ℤ_[p][X] := ∑ j : Fin g, C (lift (hb.coeff j)) * X ^ (j : ℕ)
  have hHmap : H.map red = hb := by
    ext n
    simp only [H, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      finset_sum_coeff, coeff_C_mul_X_pow, hlift]
    by_cases hn : n < g
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun b _ hb' => if_neg (fun h => hb' (Fin.ext h.symm)))
        (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun b _ => if_neg (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨fun j => (lift (hb.coeff j) : ℚ_[p]), fun j => PadicInt.norm_le_one _, fun col => ?_⟩
  have hsum : ∑ j : Fin g, (lift (hb.coeff j) : ℚ_[p]) * ((φ col (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]) =
      ((φ col H : ℤ_[p]) : ℚ_[p]) := by
    simp only [H, map_sum, PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : C (lift (hb.coeff j)) * X ^ (j : ℕ) = lift (hb.coeff j) • (X ^ (j : ℕ) : ℤ_[p][X]) :=
      (smul_eq_C_mul _).symm
    rw [e, LinearMap.map_smul, smul_eq_mul, PadicInt.coe_mul]
  rw [hsum]
  have hz : red (φ col H - if col = col₀ then 1 else 0) = 0 := by
    rw [map_sub, hcompat, hHmap, hv]; split_ifs <;> simp
  have := norm_lt_one_of_red_eq_zero hz
  rw [PadicInt.norm_def] at this
  convert this using 2
  split_ifs <;> simp

end Risch.JacK
