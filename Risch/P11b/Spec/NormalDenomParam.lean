import Risch.Rde.NormalDenom

/-!
# P11b: the parametric normal denominator, local form (Bronstein Thm 7.1.1, p.219, via Thm 6.1.2)

For `Dy + f·y = g` with `f` weakly normalized, at a normal irreducible `π`: if `y` has a pole of
order `n` there, then `g` has a pole of order exactly `n + m`, with `m = max(1, δ)` and `δ` the
pole order of `f` (P8's `valuation_mul_h_le_one`). The parametric version only knows an **upper
bound** `ε` on the pole order of the right side `Σ cᵢ·gᵢ` (from the lcm of the denominators), so it
asks of `H` only that `ord_π H ≥ n` whenever `n + max(1, δ) ≤ ε`.
-/

namespace Risch.P11b

open Polynomial WithZero Risch.Rde
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-- **The parametric local lemma.** -/
theorem valuation_mul_le_one_param (η : k[X]) (f g : RatFunc k) (hwn : IsWeaklyNormalized η f)
    (y : RatFunc k) (hy : (Δ η) y + f * y = g) {π : k[X]} (hπ : Irreducible π)
    (hπn : IsNormalPoly η π) {δ ε : ℤ} (hδ : valuationAt hπ (φ f.denom) = exp (-δ))
    (hgε : valuationAt hπ g ≤ exp ε) (H : RatFunc k) (hH1 : valuationAt hπ H ≤ 1)
    (hH : ∀ n : ℤ, 0 < n → n + max 1 δ ≤ ε → valuationAt hπ H ≤ exp (-n)) :
    valuationAt hπ (y * H) ≤ 1 := by
  set ν := valuationAt hπ
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul, map_zero]; exact zero_le
  obtain ⟨ey, hey⟩ := exists_valuation_eq_exp hπ hy0
  by_cases hey0 : 0 ≤ ey
  · rw [map_mul, hey]
    exact mul_le_one' (by rw [← exp_zero, exp_le_exp]; omega) hH1
  push Not at hey0
  set n : ℤ := -ey with hn
  have hfd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hδ0 : 0 ≤ δ := by
    have := valuation_algebraMap_le_one hπ f.denom
    rw [hδ, ← exp_zero, exp_le_exp] at this; omega
  have hf := valuation_of_denom hπ (show f.denom = 1 * f.denom by rw [one_mul])
    (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) hδ hδ0
  have hgy : g = y * ((Δ η) y / y + f) := by rw [← hy]; field_simp
  have hL : ν ((Δ η) y / y) = exp 1 := valuation_logDeriv_eq hπ hπn hy0 hey (by omega)
  set m : ℤ := if δ ≤ 1 then 1 else δ with hm
  have hLf : ν ((Δ η) y / y + f) = exp m := by
    rcases lt_trichotomy δ 1 with hδ1 | hδ1 | hδ1
    · have h0 : δ = 0 := by omega
      have hfv := hf.2 h0
      have : ν f < ν ((Δ η) y / y) := by
        rw [hL]; exact hfv.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)
      rw [Valuation.map_add_eq_of_lt_left _ this, hL, hm]
      simp only [show δ ≤ 1 by omega, ↓reduceIte]
    · rw [hm]
      simp only [show δ ≤ 1 by omega, ↓reduceIte]
      have hfv : ν f = exp 1 := by rw [hf.1 (by omega), hδ1]
      have hπd : π ∣ f.denom := by
        rw [← valuation_algebraMap_lt_one_iff hπ, hδ, hδ1, ← exp_zero, exp_lt_exp]; norm_num
      obtain ⟨w, hdw⟩ := hπd
      have hπw : ¬ π ∣ w := by
        rintro ⟨w', rfl⟩
        have h2 : ν (φ f.denom) ≤ exp (-2) := by
          rw [hdw, show π * (π * w') = π ^ 2 * w' by ring, map_mul, map_mul, map_pow, map_pow,
            valuation_algebraMap_self]
          calc exp (-1 : ℤ) ^ 2 * ν (φ w') ≤ exp (-1 : ℤ) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (valuation_algebraMap_le_one hπ _) zero_le
            _ = exp (-2) := by rw [mul_one, ← exp_nsmul]; rfl
        rw [hδ, hδ1, exp_le_exp] at h2; omega
      have hπ0 : π ≠ 0 := hπ.ne_zero
      have hnpos : 0 < n.toNat := by omega
      have hwn' := hwn π hπ hπn (fun h2 => hπw (by
          rw [hdw, pow_two] at h2; exact (mul_dvd_mul_iff_left hπ0).mp h2))
        (hdw ▸ dvd_mul_right π w) n.toNat hnpos
      rw [hdw, mul_div_cancel_left₀ _ hπ0] at hwn'
      have hpole := valuation_sub_logDeriv_le_one_iff hπ η f.num f.denom w hdw hπw (n.toNat : k)
      have hnot' : ¬ π ∣ f.num - C (n.toNat : k) * (𝒟 η) f.denom := by
        intro h
        apply hwn'
        have : f.num - C (n.toNat : k) * (𝒟 η) π * w =
            (f.num - C (n.toNat : k) * (𝒟 η) f.denom) + π * (C (n.toNat : k) * (𝒟 η) w) := by
          rw [hdw, implicitDeriv_mul]; ring
        rw [this]
        exact dvd_add h (dvd_mul_right _ _)
      have hcast : algebraMap k (RatFunc k) (n.toNat : k) = ((n : ℤ) : RatFunc k) := by
        rw [map_natCast]; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n))
      rw [RatFunc.num_div_denom, hcast] at hpole
      have hB : ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) = exp 1 := by
        have hgt : 1 < ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) := by
          by_contra h; push Not at h; exact hnot' (hpole.mp h)
        have hle : ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) ≤ exp 1 := by
          refine (Valuation.map_sub _ _ _).trans (max_le (le_of_eq hfv) ?_)
          rw [map_mul, valuation_intCast hπ (by omega), one_mul, valuation_deriv_div_self hπ hπn]
        have hne : f - (n : RatFunc k) * ((Δ η) (φ π) / φ π) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hgt; exact absurd hgt (not_lt.mpr zero_le)
        obtain ⟨j, hj⟩ := exists_valuation_eq_exp hπ hne
        rw [hj, ← exp_zero, exp_lt_exp] at hgt
        rw [hj, exp_le_exp] at hle
        rw [hj]; congr 1; omega
      have hA := valuation_logDeriv_sub_le_one hπ η hy0 hey
      have hsplit : (Δ η) y / y + f = ((Δ η) y / y - (ey : RatFunc k) * ((Δ η) (φ π) / φ π)) +
          (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) := by
        rw [hn]; push_cast; ring
      rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by
        rw [hB]; exact hA.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)), hB]
    · have hfv := hf.1 (by omega)
      have : ν ((Δ η) y / y) < ν f := by rw [hL, hfv, exp_lt_exp]; omega
      rw [Valuation.map_add_eq_of_lt_right _ this, hfv, hm]
      simp only [show ¬ δ ≤ 1 by omega, ↓reduceIte]
  have hgv : ν g = exp (n + m) := by
    rw [hgy, map_mul, hey, hLf, ← exp_add, hn]
  have hεn : n + max 1 δ ≤ ε := by
    rw [hgv, exp_le_exp] at hgε
    have : m = max 1 δ := by rw [hm]; split_ifs <;> omega
    omega
  rw [map_mul, hey]
  calc _ ≤ exp n * exp (-n) := mul_le_mul_of_nonneg_left (hH n (by omega) hεn) zero_le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

end Risch.P11b
