import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum
import Risch.Lint.DroppedHyp

/-!
# ADR 0027 K3 (M-1): N-th roots of power series descend (characteristic 0)

If `1 + w` (`w(0) = 0`) over `L` has `(1 + w)^N` defined over a subfield `K` (`N ≥ 1`, `L` of
characteristic 0), then `w` is defined over `K` (`descend_pow`): the coefficient of `tⁿ` in
`(1 + w)^N` is `N·wₙ` plus terms in `w₀, …, w_{n−1}`. Applied to the reversed polynomials, a disc's
zero polynomial `Z = W^N` over `ℤ_p` gives `W` over `ℚ_p`.
-/

namespace Risch.JacK

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [CharZero L] (ι : K →+* L)

/-- Coefficient `n` of `w^i` (`i ≥ 2`, `w(0) = 0`) depends only on `w`'s coefficients below `n`. -/
lemma coeff_pow_eq_of_trunc {w w' : PowerSeries L} (hw : constantCoeff w = 0)
    (hw' : constantCoeff w' = 0) {n : ℕ} (h : ∀ m < n, coeff m w = coeff m w') {i : ℕ}
    (hi : 2 ≤ i) : coeff n (w ^ i) = coeff n (w' ^ i) := by
  -- `w ≡ w' (mod Xⁿ)` and both are `≡ 0 (mod X)`, so `w^i ≡ w'^i (mod X^{n+1})`
  have hd : X ^ n ∣ w - w' := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, h m hm, sub_self]
  have hX : X ∣ w := X_dvd_iff.2 hw
  have hX' : X ∣ w' := X_dvd_iff.2 hw'
  have key : X ^ (n + 1) ∣ w ^ i - w' ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have hfac : w ^ (j + 2) - w' ^ (j + 2) =
        (∑ k ∈ Finset.range (j + 2), w ^ k * w' ^ (j + 2 - 1 - k)) * (w - w') :=
      (geom_sum₂_mul w w' (j + 2)).symm
    rw [hfac, pow_succ, mul_comm (X ^ n) X]
    refine mul_dvd_mul (Finset.dvd_sum fun k hk => ?_) hd
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0, pow_zero, one_mul]
      exact hX'.trans (dvd_pow_self _ (by omega))
    · exact (hX.trans (dvd_pow_self _ hk0.ne')).mul_right _
  rw [X_pow_dvd_iff] at key
  have := key n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- **N-th roots descend.** -/
theorem descend_pow {N : ℕ} (hN : 1 ≤ N) {w : PowerSeries L} (hw : constantCoeff w = 0)
    {z : PowerSeries K} (hz : (1 + w) ^ N = PowerSeries.map ι z) :
    ∀ n, coeff n w ∈ Set.range ι := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose a ha using ih
    -- the truncation of `w` below `n`, over `K`
    set wK : PowerSeries K := PowerSeries.mk fun m => if h : m < n ∧ m ≠ 0 then a m h.1 else 0
    have hwK : constantCoeff (PowerSeries.map ι wK) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_mk, dif_neg (by simp), map_zero]
    have hagree : ∀ m < n, coeff m w = coeff m (PowerSeries.map ι wK) := by
      intro m hm
      rw [coeff_map, coeff_mk]
      by_cases h0 : m = 0
      · subst h0; simp [hw]
      · rw [dif_pos ⟨hm, h0⟩, ha m hm]
    -- expand `(1 + w)^N`
    have hexp : ∀ v : PowerSeries L, coeff n ((1 + v) ^ N) =
        ∑ i ∈ Finset.range (N + 1), (N.choose i : L) * coeff n (v ^ i) := by
      intro v
      rw [add_comm, add_pow, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, mul_comm, ← map_natCast (C (R := L)), coeff_C_mul]
    have hsplit : ∀ v : PowerSeries L, coeff n ((1 + v) ^ N) =
        (if n = 0 then 1 else 0) + N * coeff n v +
          ∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : L) * coeff n (v ^ i) := by
      intro v
      rw [hexp, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_one_right,
        pow_one, coeff_one]
      rw [show 0 + 1 + 1 = 2 from rfl, Nat.choose_one_right, zero_add, pow_one]
      ring
    have h1 := hsplit w
    have h2 := hsplit (PowerSeries.map ι wK)
    have hrest : ∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : L) * coeff n (w ^ i) =
        ∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : L) * coeff n ((PowerSeries.map ι wK) ^ i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [coeff_pow_eq_of_trunc hw hwK hagree (Finset.mem_Ico.1 hi).1]
    rw [hz, coeff_map] at h1
    -- the rest is over `K`
    have hK : ∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : L) * coeff n ((PowerSeries.map ι wK) ^ i) =
        ι (∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : K) * coeff n (wK ^ i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_natCast, ← map_pow, coeff_map]
    have hN0 : (N : K) ≠ 0 := by
      intro h0
      have : (N : L) = 0 := by rw [← map_natCast ι, h0, map_zero]
      exact (Nat.cast_ne_zero.2 (by omega)) this
    refine ⟨(N : K)⁻¹ * (coeff n z - (if n = 0 then 1 else 0) -
      ∑ i ∈ Finset.Ico 2 (N + 1), (N.choose i : K) * coeff n (wK ^ i)), ?_⟩
    rw [map_mul, map_inv₀, map_natCast, map_sub, map_sub, ← hK, ← hrest, h1, apply_ite ι,
      map_one, map_zero]
    have hNL : (N : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring

end Risch.JacK
