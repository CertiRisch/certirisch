import Risch.G5.K.S5Psi
import Risch.G5.Base.S5Prep

/-!
# K0-3 step 4: ADR 0038 P4, part 21 over `K`: the coordinates mod `p`

`coords_finalσ`: `main`'s `coords_final` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]`
(class σ (kind 1), for every `σ₀`); its conclusion reads the service (`pIntK R`, `pZeroK R`), so it
says which embedding by `R.Realizes σ₀`. `norm_coeff_C_mul_pow_leσ` likewise.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial

section Emb

variable {p : ℕ} [Fact p.Prime]

lemma norm_coeff_C_mul_pow_leσ (σ₀ : K →+* ℚ_[p]) (u a : K) (ha : ‖σ₀ a‖ ≤ 1) (K' i : ℕ) :
    ‖σ₀ ((Polynomial.C u * (X - Polynomial.C a) ^ K').coeff i)‖ ≤ ‖σ₀ u‖ := by
  rw [coeff_C_mul, map_mul, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  have hI : G5.IntP (((X - Polynomial.C a) ^ K').map σ₀) := by
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, sub_eq_add_neg, ← map_neg]
    exact (G5.intP_X_add_C _ (by rw [norm_neg]; exact ha)).pow K'
  have := hI i
  rwa [coeff_map] at this

end Emb

/-- **The coordinates mod `p`.** -/
theorem coords_finalσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
    {n : ℕ} (b : Fin n → K[X]) (xA : K) (hx : ‖σ₀ xA‖ ≤ 1) (K' df : ℕ)
    (hdf : 1 ≤ df) (hint : ∀ j i, ‖σ₀ ((b j).coeff i)‖ ≤ 1)
    (hunit : ∃ j i, ‖σ₀ ((b j).coeff i)‖ = 1)
    (hshift : ∀ j, ∀ i < K', ‖(((b j).map σ₀).comp (X + Polynomial.C (σ₀ xA))).coeff i‖ < 1)
    (hdeg : ∀ j, b j ≠ 0 → n * (b j).natDegree + (j : ℕ) * df ≤ n * K') :
    ∃ u : K, u ≠ 0 ∧ (∀ j i, pIntK R ((Polynomial.C u⁻¹ * b j).coeff i) = true) ∧
      (∀ j : Fin n, (j : ℕ) = 0 → ∀ i,
        pZeroK R ((Polynomial.C u⁻¹ * b j - (X - Polynomial.C xA) ^ K').coeff i) = true) ∧
      (∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, pZeroK R ((Polynomial.C u⁻¹ * b j).coeff i) = true) := by
  classical
  have hdegK : ∀ j, (b j).natDegree ≤ K' := by
    intro j
    by_cases hb : b j = 0
    · rw [hb, natDegree_zero]; exact Nat.zero_le _
    · have h := hdeg j hb
      have hn : 0 < n := Fin.pos j
      by_contra hlt
      have : n * K' < n * (b j).natDegree := Nat.mul_lt_mul_of_pos_left (by omega) hn
      omega
  have hdegK1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → (b j).coeff K' = 0 := by
    intro j hj
    by_cases hb : b j = 0
    · rw [hb, coeff_zero]
    · have h := hdeg j hb
      have hn : 0 < n := Fin.pos j
      have h1 : 1 ≤ (j : ℕ) * df := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hj (by omega))
      have hlt : (b j).natDegree < K' := by
        by_contra hge
        have : n * K' ≤ n * (b j).natDegree := Nat.mul_le_mul_left n (by omega)
        omega
      exact coeff_eq_zero_of_natDegree_lt hlt
  have hsm := fun j => poly_smallσ σ₀ (b j) (hint j) xA hx K' (hdegK j) (hshift j)
  have hsm1 : ∀ j : Fin n, (j : ℕ) ≠ 0 → ∀ i, ‖σ₀ ((b j).coeff i)‖ < 1 := by
    intro j hj i
    have := hsm j i
    rwa [hdegK1 j hj, map_zero, zero_mul, sub_zero] at this
  obtain ⟨j₀, i₀, hu₀⟩ := hunit
  have hj₀ : (j₀ : ℕ) = 0 := by
    by_contra hne
    have := hsm1 j₀ hne i₀
    rw [hu₀] at this; exact lt_irrefl _ this
  set u := (b j₀).coeff K' with hudef
  have hu1 : ‖σ₀ u‖ = 1 := by
    refine le_antisymm (hint _ _) (not_lt.1 fun hlt => ?_)
    have h1 := hsm j₀ i₀
    have h2 := norm_coeff_C_mul_pow_leσ σ₀ u xA hx K' i₀
    have h3 : (b j₀).coeff i₀ = (b j₀ - Polynomial.C u * (X - Polynomial.C xA) ^ K').coeff i₀ +
        (Polynomial.C u * (X - Polynomial.C xA) ^ K').coeff i₀ := by rw [coeff_sub]; ring
    have h4 : ‖σ₀ ((b j₀).coeff i₀)‖ < 1 := by
      rw [h3, map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt h1 (lt_of_le_of_lt h2 hlt))
    rw [hu₀] at h4; exact lt_irrefl _ h4
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hu1; exact zero_ne_one hu1
  have hscale : ∀ q : K, ‖σ₀ (u⁻¹ * q)‖ = ‖σ₀ q‖ := by
    intro q; rw [map_mul, norm_mul, map_inv₀, norm_inv, hu1, inv_one, one_mul]
  refine ⟨u, hu0, fun j i => ?_, fun j hj i => ?_, fun j hj i => ?_⟩
  · rw [coeff_C_mul]; exact pInt_of_normσ R hR _ (by rw [hscale]; exact hint j i)
  · have hjj : j = j₀ := Fin.ext (by omega)
    subst hjj
    refine pZero_of_normσ R hR _ ?_
    have : (Polynomial.C u⁻¹ * b j - (X - Polynomial.C xA) ^ K').coeff i =
        u⁻¹ * (b j - Polynomial.C u * (X - Polynomial.C xA) ^ K').coeff i := by
      rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hu0,
        one_mul]
    rw [this, hscale]; exact hsm j i
  · rw [coeff_C_mul]; exact pZero_of_normσ R hR _ (by rw [hscale]; exact hsm1 j hj i)

end Risch.G5.K
