import Risch.AlgC.M4.P6.RedModelP

/-!
# ADR 0062 P6-D11–D13 (signed off 2026-12-10): tests of the reduction on P

On the Fermat cubic `y³ + x³ + 1`, `p = 7`:
* an integral point reduces coordinatewise: `(0, −1) ↦ .inl (0, −1)`;
* **a point with `‖ξ‖ > 1` reduces through the `.inr` case** (§2.27.18): every `𝕂`-point with `ξ = 1/7` goes to
  `.inr ū` with `ū³ + 1 = 0`, a point at infinity of `C̄` (`w = η/ξ = 7η` has `w³ = −344 ≡ −1`);
* a point at infinity reduces to `.inr (rd u)`;
* `redDivσP 0 = 0`;
* **negative:** an affine point is never over a place at infinity, nor a point at infinity over a finite place.

The place-level tests (the place over `(0, −1)` reduces to `.inl (0, 6)` with multiplicity 1; `(0, 1)` is not over
it) need the link lemmas of P6 (C), and are added with them (ADR §2.27.18).
-/

open Risch.AlgC.M4.P6 Risch.AlgC.M3 Polynomial Valued

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

local notation "𝕂7" => PadicAlgCl 7

example : redPtP (p := 7) (.inl (0, -1)) = .inl (0, -1) := by
  rw [redPtP_int _ _ (by simp)]
  have h0 : Risch.JacK.rd (0 : 𝕂7) = 0 := by simpa using Risch.JacK.rd_natCast (p := 7) 0
  have h1 : Risch.JacK.rd (-1 : 𝕂7) = -1 := by rw [Risch.JacK.rd_neg (by simp), Risch.JacK.rd_one]
  rw [h0, h1]

/-- **`‖ξ‖ > 1` goes through `.inr`.** -/
example (η : 𝕂7) (h : η ^ 3 + ((7 : 𝕂7)⁻¹) ^ 3 + 1 = 0) :
    ∃ u : 𝓀[𝕂7], redPtP (.inl ((7 : 𝕂7)⁻¹, η)) = .inr u ∧ u ^ 3 + 1 = 0 := by
  have h7 : ‖(7 : 𝕂7)‖ < 1 := by exact_mod_cast Risch.JacK.norm_p_lt_one (p := 7)
  have h70 : (7 : 𝕂7) ≠ 0 := by exact_mod_cast (show ((7 : ℕ) : 𝕂7) ≠ 0 from Nat.cast_ne_zero.2 (by norm_num))
  have h7pos : 0 < ‖(7 : 𝕂7)‖ := norm_pos_iff.2 h70
  have hξ : ¬ ‖(7 : 𝕂7)⁻¹‖ ≤ 1 := by
    rw [norm_inv]; intro hle
    have := (inv_le_one₀ h7pos).1 hle
    linarith
  refine ⟨_, redPtP_nonint _ _ hξ, ?_⟩
  have hw7 : η / (7 : 𝕂7)⁻¹ = 7 * η := by rw [div_inv_eq_mul, mul_comm]
  rw [hw7]
  have hc : (7 : 𝕂7) ^ 3 * ((7 : 𝕂7)⁻¹) ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h70, one_pow]
  have hw : (7 * η) ^ 3 = -((344 : ℕ) : 𝕂7) := by push_cast; linear_combination 343 * h - hc
  have h344 : ‖((344 : ℕ) : 𝕂7)‖ ≤ 1 := by
    rw [← map_natCast (algebraMap ℚ_[7] 𝕂7) 344, norm_algebraMap',
      show ((344 : ℕ) : ℚ_[7]) = (((344 : ℕ) : ℤ_[7]) : ℚ_[7]) by push_cast; rfl, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _
  have hwn : ‖(7 : 𝕂7) * η‖ ≤ 1 := by
    have h3 : ‖(7 : 𝕂7) * η‖ ^ 3 ≤ 1 := by rw [← norm_pow, hw, norm_neg]; exact h344
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h3
  rw [← Risch.JacK.rd_pow hwn, hw, Risch.JacK.rd_neg h344, Risch.JacK.rd_natCast]
  have : ((344 : ℕ) : 𝓀[𝕂7]) = 1 := by
    rw [show (344 : ℕ) = 1 + 7 * 49 by norm_num, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero 𝓀[𝕂7] 7, zero_mul,
      add_zero, Nat.cast_one]
  rw [this]; ring

example (u : 𝕂7) : redPtP (.inr u) = .inr (Risch.JacK.rd u) := redPtP_inr u

example {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ₀ : K →+* ℚ_[7]) (C : Risch.GC.Curve K)
    [Fact (Irreducible C.toPolyK)] : redDivσP σ₀ C 0 = 0 := redDivσP_zero σ₀ C

-- negative controls
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {T : Type} [Field T] (σ : K →+* T)
    (C : Risch.GC.Curve K) [Fact (Irreducible C.toPolyK)] (w : Risch.GC.K.InfPlace C) (ξ η : T) :
    ¬ OverPlσP σ C (.inr w) (.inl (ξ, η)) := by simp [OverPlσP]

example {K : Type} [Field K] [DecidableEq K] [CharZero K] {T : Type} [Field T] (σ : K →+* T)
    (C : Risch.GC.Curve K) [Fact (Irreducible C.toPolyK)] (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (u : T) : ¬ OverPlσP σ C (.inl v) (.inr u) := by simp [OverPlσP]
