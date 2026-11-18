import Risch.G5.S5Psi

/-!
# ADR 0038 P4, part 21: the coordinates mod `p`

`coords_final`: let `b` be Gauss-normalized (all coefficients `p`-integral, one a `p`-unit), with
every `b_j(x_A + t)` small below `tᴷ` and the weighted degree bound `n·deg b_j + j·deg f ≤ n·K`
(`deg f ≥ 1`). Then `deg b_j < K` for `j ≥ 1`, so `b_j ≡ 0`, and `b₀ ≡ u·(x − x_A)ᴷ` with `u = b₀[K]`
a `p`-unit; dividing by `u` gives Lemma S′'s congruences.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma norm_coeff_C_mul_pow_le (u a : ℚ) (ha : ‖((a : ℚ) : ℚ_[p])‖ ≤ 1) (K i : ℕ) :
    ‖((((Polynomial.C u * (X - Polynomial.C a) ^ K).coeff i : ℚ)) : ℚ_[p])‖ ≤ ‖((u : ℚ) : ℚ_[p])‖ := by
  rw [coeff_C_mul, Rat.cast_mul, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  have hI : IntP (((X - Polynomial.C a) ^ K).map (algebraMap ℚ ℚ_[p])) := by
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, sub_eq_add_neg, ← map_neg]
    exact (intP_X_add_C _ (by rw [norm_neg, eq_ratCast]; exact ha)).pow K
  have := hI i
  rwa [coeff_map, eq_ratCast] at this

/-- **The coordinates mod `p`.** -/
theorem coords_final {n : ℕ} (b : Fin n → ℚ[X]) (xA : ℚ) (hx : ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1) (K df : ℕ)
    (hdf : 1 ≤ df) (hint : ∀ j i, ‖(((b j).coeff i : ℚ) : ℚ_[p])‖ ≤ 1)
    (hunit : ∃ j i, ‖(((b j).coeff i : ℚ) : ℚ_[p])‖ = 1)
    (hshift : ∀ j, ∀ i < K,
      ‖(((b j).map (algebraMap ℚ ℚ_[p])).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).coeff i‖ < 1)
    (hdeg : ∀ j, b j ≠ 0 → n * (b j).natDegree + (j : ℕ) * df ≤ n * K) :
    ∃ u : ℚ, u ≠ 0 ∧ (∀ j i, pInt p ((Polynomial.C u⁻¹ * b j).coeff i) = true) ∧
      (∀ j : Fin n, (j : ℕ) = 0 → ∀ i,
        pZero p ((Polynomial.C u⁻¹ * b j - (X - Polynomial.C xA) ^ K).coeff i) = true) ∧
      (∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, pZero p ((Polynomial.C u⁻¹ * b j).coeff i) = true) := by
  classical
  -- the degree bounds
  have hdegK : ∀ j, (b j).natDegree ≤ K := by
    intro j
    by_cases hb : b j = 0
    · rw [hb, natDegree_zero]; exact Nat.zero_le _
    · have h := hdeg j hb
      have hn : 0 < n := Fin.pos j
      by_contra hlt
      have : n * K < n * (b j).natDegree := Nat.mul_lt_mul_of_pos_left (by omega) hn
      omega
  have hdegK1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → (b j).coeff K = 0 := by
    intro j hj
    by_cases hb : b j = 0
    · rw [hb, coeff_zero]
    · have h := hdeg j hb
      have hn : 0 < n := Fin.pos j
      have h1 : 1 ≤ (j : ℕ) * df := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hj (by omega))
      have hlt : (b j).natDegree < K := by
        by_contra hge
        have : n * K ≤ n * (b j).natDegree := Nat.mul_le_mul_left n (by omega)
        omega
      exact coeff_eq_zero_of_natDegree_lt hlt
  -- smallness from `poly_small`
  have hsm := fun j => poly_small (b j) (hint j) xA hx K (hdegK j) (hshift j)
  have hsm1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, ‖(((b j).coeff i : ℚ) : ℚ_[p])‖ < 1 := by
    intro j hj i
    have := hsm j i
    rwa [hdegK1 j hj, map_zero, zero_mul, sub_zero] at this
  -- the unit sits in `b₀`, so `u = b₀[K]` is a unit
  obtain ⟨j₀, i₀, hu₀⟩ := hunit
  have hj₀ : (j₀ : ℕ) = 0 := by
    by_contra hne
    have := hsm1 j₀ hne i₀
    rw [hu₀] at this; exact lt_irrefl _ this
  set u := (b j₀).coeff K with hudef
  have hu1 : ‖((u : ℚ) : ℚ_[p])‖ = 1 := by
    refine le_antisymm (hint _ _) (not_lt.1 fun hlt => ?_)
    have h1 := hsm j₀ i₀
    have h2 := norm_coeff_C_mul_pow_le (p := p) u xA hx K i₀
    have h3 : (b j₀).coeff i₀ = (b j₀ - Polynomial.C u * (X - Polynomial.C xA) ^ K).coeff i₀ +
        (Polynomial.C u * (X - Polynomial.C xA) ^ K).coeff i₀ := by rw [coeff_sub]; ring
    have h4 : ‖(((b j₀).coeff i₀ : ℚ) : ℚ_[p])‖ < 1 := by
      rw [h3, Rat.cast_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt h1 (lt_of_le_of_lt h2 hlt))
    rw [hu₀] at h4; exact lt_irrefl _ h4
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero, norm_zero] at hu1; exact zero_ne_one hu1
  have hscale : ∀ q : ℚ, ‖(((u⁻¹ * q : ℚ)) : ℚ_[p])‖ = ‖((q : ℚ) : ℚ_[p])‖ := by
    intro q; rw [Rat.cast_mul, norm_mul, Rat.cast_inv, norm_inv, hu1, inv_one, one_mul]
  refine ⟨u, hu0, fun j i => ?_, fun j hj i => ?_, fun j hj i => ?_⟩
  · rw [coeff_C_mul]; exact pInt_of_norm _ (by rw [hscale]; exact hint j i)
  · have hjj : j = j₀ := Fin.ext (by omega)
    subst hjj
    refine pZero_of_norm _ ?_
    have : (Polynomial.C u⁻¹ * b j - (X - Polynomial.C xA) ^ K).coeff i =
        u⁻¹ * (b j - Polynomial.C u * (X - Polynomial.C xA) ^ K).coeff i := by
      rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hu0,
        one_mul]
    rw [this, hscale]; exact hsm j i
  · rw [coeff_C_mul]; exact pZero_of_norm _ (by rw [hscale]; exact hsm1 j hj i)

end Risch.G5
