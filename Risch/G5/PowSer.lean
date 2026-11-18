import Risch.G5.ResStep

/-!
# ADR 0038 P7, part 1: `powSer` computes `F^α`

`powSer_spec`: if `F(0) = 1`, `G(0) = 1` and `F·G′ = α·F′·G` (power series over a field of
characteristic `0`), then the first `K` entries of `powSer α F K` are `G`'s coefficients, as long as
the list `F` agrees with the series `F` below `K`. (`powSer`'s step is the coefficient recurrence
`(k + 1)·G_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·G_{k−i}` of the differential equation.)
-/

namespace Risch.G5

open Polynomial

/-- `powSer`'s step. -/
def pwRec (α : ℚ) (F s : List ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)

/-- `powSer` without the truncation test. -/
def pw (α : ℚ) (F : List ℚ) (m : ℕ) : List ℚ :=
  (List.range m).foldl (fun s k => s ++ [pwRec α F s k]) [1]

lemma foldl_congr_mem {β : Type*} (g g' : β → ℕ → β) :
    ∀ (l : List ℕ) (s : β), (∀ k ∈ l, ∀ s, g s k = g' s k) → l.foldl g s = l.foldl g' s
  | [], _, _ => rfl
  | k :: l, s, h => by
    simp only [List.foldl_cons]
    rw [h k List.mem_cons_self s]
    exact foldl_congr_mem g g' l _ fun k' hk' => h k' (List.mem_cons_of_mem _ hk')

lemma powSer_eq_pw (α : ℚ) (F : List ℚ) (m : ℕ) : powSer α F (m + 1) = pw α F m := by
  unfold powSer pw
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [lt_self_iff_false, ↓reduceIte]
  refine foldl_congr_mem _ _ _ _ fun k hk s => ?_
  have hk' : k + 1 < m + 1 := by have := List.mem_range.1 hk; omega
  simp only [hk', ↓reduceIte]
  rfl

lemma pw_succ (α : ℚ) (F : List ℚ) (m : ℕ) : pw α F (m + 1) = pw α F m ++ [pwRec α F (pw α F m) m] := by
  unfold pw
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma length_pw (α : ℚ) (F : List ℚ) : ∀ m, (pw α F m).length = m + 1
  | 0 => rfl
  | m + 1 => by rw [pw_succ, List.length_append, length_pw α F m]; rfl

lemma sget_pw_mono (α : ℚ) (F : List ℚ) (k m : ℕ) (hk : k ≤ m) :
    ∀ d, sget (pw α F (m + d)) k = sget (pw α F m) k
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, pw_succ, sget, List.getD_append _ _ _ _ (by rw [length_pw]; omega)]
    exact sget_pw_mono α F k m hk d

lemma sget_pw_zero (α : ℚ) (F : List ℚ) (m : ℕ) : sget (pw α F m) 0 = 1 := by
  have := sget_pw_mono α F 0 0 (le_refl _) m
  rw [zero_add] at this
  rw [this]; rfl

lemma sget_pw_succ (α : ℚ) (F : List ℚ) (k : ℕ) :
    sget (pw α F (k + 1)) (k + 1) = pwRec α F (pw α F k) k := by
  rw [pw_succ, sget, List.getD_append_right _ _ _ _ (by rw [length_pw])]
  simp [length_pw]

/-- The step reads only entries `≤ k`. -/
lemma pwRec_congr (α : ℚ) (F s s' : List ℚ) (k : ℕ) (h : ∀ i ≤ k, sget s i = sget s' i) :
    pwRec α F s k = pwRec α F s' k := by
  unfold pwRec
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [h (k - i) (Nat.sub_le _ _)]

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
  rw [powSer_eq_pw]
  -- entries of `pw k` up to `k`
  have key : ∀ k, k ≤ m → ∀ i ≤ k, ((sget (pw α F k) i : ℚ) : K) = PowerSeries.coeff i G := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi, sget_pw_zero, Rat.cast_one, hG0]
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · have := sget_pw_mono α F i k (by omega) 1
        rw [this]; exact ih (by omega) i (by omega)
      · have hi' : i = k + 1 := by omega
        subst hi'
        rw [sget_pw_succ]
        have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hrec := coeff_rec (α : K) Fs G hF0 hode k
        have hlist : ∀ (h : ℕ → K) (n : ℕ), ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i :=
          fun h n => rfl
        have hsum : ((pwRec α F (pw α F k) k : ℚ) : K) * ((k : K) + 1) =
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
