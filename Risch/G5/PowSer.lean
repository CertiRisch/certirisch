import Risch.G5.ResStep
import Risch.G5.TaylorPrefix

/-!
# ADR 0038 P7, part 1: `powSer` computes `F^α`

`powSer_spec`: if `F(0) = 1`, `G(0) = 1` and `F·G′ = α·F′·G` (power series over a field of
characteristic `0`), then the first `K` entries of `powSer α F K` are `G`'s coefficients, as long as
the list `F` agrees with the series `F` below `K`. (`powSer`'s step is the coefficient recurrence
`(k + 1)·G_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·G_{k−i}` of the differential equation.)
-/

namespace Risch.G5

open Polynomial

/-- The new coefficient of `psStep` (G5b's step of `powSer`). -/
def pwRec (α : ℚ) (F s : List ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)

lemma psStep_eq (α : ℚ) (F s : List ℚ) (k : ℕ) : psStep α F s k = s ++ [pwRec α F s k] := rfl

lemma sget_psIter_zero (α : ℚ) (F : List ℚ) (m : ℕ) : sget (psIter α F m) 0 = 1 := by
  rw [sget_psIter_mono α F 0 m (Nat.zero_le _) 0 le_rfl]; rfl

lemma sget_psIter_new (α : ℚ) (F : List ℚ) (k : ℕ) :
    sget (psIter α F (k + 1)) (k + 1) = pwRec α F (psIter α F k) k := by
  rw [psIter_succ, psStep_eq, sget, List.getD_append_right _ _ _ _ (by rw [length_psIter])]
  simp [length_psIter]

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **The recurrence from the differential equation.** -/
lemma coeff_rec (α : K) (Fs G : PowerSeries K) (hF0 : PowerSeries.coeff 0 Fs = 1)
    (hode : Fs * PowerSeries.derivative G = PowerSeries.C α * PowerSeries.derivative Fs * G)
    (k : ℕ) : ((k : K) + 1) * PowerSeries.coeff (k + 1) G =
      ∑ i ∈ Finset.range (k + 1), (α * ((i : K) + 1) - ((k : K) - i)) *
        PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G := by
  have h := congrArg (PowerSeries.coeff k) hode
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_derivative] at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, hF0, one_mul] at h
  -- the shifted left sum, extended by a zero term
  have hL : ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) Fs *
      (PowerSeries.coeff (k - (i + 1) + 1) G * (((k - (i + 1) : ℕ) : K) + 1)) =
      ∑ i ∈ Finset.range (k + 1), ((k : K) - i) * PowerSeries.coeff (i + 1) Fs *
        PowerSeries.coeff (k - i) G := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show k - (i + 1) + 1 = k - i by omega, show ((k - (i + 1) : ℕ) : K) + 1 = (k : K) - i by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    ring
  rw [hL] at h
  rw [show ∑ i ∈ Finset.range (k + 1), (α * ((i : K) + 1) - ((k : K) - i)) *
      PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G =
      α * ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (i + 1) Fs * ((i : K) + 1) *
        PowerSeries.coeff (k - i) G -
      ∑ i ∈ Finset.range (k + 1), ((k : K) - i) * PowerSeries.coeff (i + 1) Fs *
        PowerSeries.coeff (k - i) G by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring]
  linear_combination h

/-- **`powSer` computes `F^α`.** -/
theorem powSer_spec (α : ℚ) (F : List ℚ) (Fs G : PowerSeries K) (m : ℕ)
    (hF : ∀ i ≤ m, ((sget F i : ℚ) : K) = PowerSeries.coeff i Fs)
    (hF0 : PowerSeries.coeff 0 Fs = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (hode : Fs * PowerSeries.derivative G = PowerSeries.C (α : K) * PowerSeries.derivative Fs * G) :
    ∀ k ≤ m, ((sget (powSer α F (m + 1)) k : ℚ) : K) = PowerSeries.coeff k G := by
  rw [powSer_eq_psIter, Nat.add_sub_cancel]
  -- entries of `pw k` up to `k`
  have key : ∀ k, k ≤ m → ∀ i ≤ k, ((sget (psIter α F k) i : ℚ) : K) = PowerSeries.coeff i G := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi, sget_psIter_zero, Rat.cast_one, hG0]
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · rw [sget_psIter_mono α F k (k + 1) (by omega) i (by omega)]; exact ih (by omega) i (by omega)
      · have hi' : i = k + 1 := by omega
        subst hi'
        rw [sget_psIter_new]
        have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hrec := coeff_rec (α : K) Fs G hF0 hode k
        have hlist : ∀ (h : ℕ → K) (n : ℕ), ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i :=
          fun h n => rfl
        have hsum : ((pwRec α F (psIter α F k) k : ℚ) : K) * ((k : K) + 1) =
            ∑ i ∈ Finset.range (k + 1), ((α : K) * ((i : K) + 1) - ((k : K) - i)) *
              PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G := by
          unfold pwRec
          simp only [Rat.cast_div, Rat.cast_list_sum, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
            List.map_map]
          rw [div_mul_cancel₀ _ hk1, hlist]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          simp only [Function.comp, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
            Rat.cast_one]
          rw [hF (i + 1) (by omega), ih (by omega) (k - i) (Nat.sub_le _ _)]
        apply mul_right_cancel₀ hk1
        rw [hsum, mul_comm (PowerSeries.coeff (k + 1) G), hrec]
  have := key m le_rfl
  intro k hk
  exact this k hk

end Risch.G5
