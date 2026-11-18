import Risch.G5.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# ADR 0038 G5b: the number of holomorphic differentials

`holoIdx n D` (G5-D4) lists `g = (n − 1)(D − 1)/2` index pairs when `gcd(n, D) = 1`: for each
`1 ≤ j ≤ n − 1` there are `⌊(jD − 1)/n⌋` exponents `i`, and pairing `j` with `n − j` gives
`⌊(jD − 1)/n⌋ + ⌊((n − j)D − 1)/n⌋ = D − 1` (`n ∤ jD`).
-/

namespace Risch.G5

private lemma countP_lt_range (c : ℕ) : ∀ m : ℕ,
    (List.range m).countP (fun i => decide (i < c)) = min m c
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.countP_append, countP_lt_range c m]
    by_cases h : m < c
    · simp [h]; omega
    · simp [h]; omega

private lemma length_filterMap_ite {β : Type*} (P : ℕ → Prop) [DecidablePred P] (g : ℕ → β) :
    ∀ m : ℕ, ((List.range m).filterMap fun i => if P i then some (g i) else none).length =
      (List.range m).countP (fun i => decide (P i))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.filterMap_append, List.length_append, List.countP_append,
      length_filterMap_ite P g m]
    by_cases h : P m <;> simp [h]

/-- The exponents `i` of a fixed `j`: `⌊(jD − 1)/n⌋` of them. -/
lemma length_holo_j (n D j : ℕ) (hn : 0 < n) :
    ((List.range (j * D + 1)).filterMap fun i =>
      if n * i + n + 1 ≤ j * D then some (i, j) else none).length = (j * D - 1) / n := by
  rw [length_filterMap_ite (fun i => n * i + n + 1 ≤ j * D) (fun i => (i, j))]
  have hP : (fun i => decide (n * i + n + 1 ≤ j * D)) = fun i => decide (i < (j * D - 1) / n) := by
    funext i
    have : n * i + n + 1 ≤ j * D ↔ i < (j * D - 1) / n := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn]
      have : (i + 1) * n = n * i + n := by ring
      omega
    exact decide_eq_decide.2 this
  rw [hP, countP_lt_range]
  have : (j * D - 1) / n ≤ j * D + 1 := (Nat.div_le_self _ _).trans (by omega)
  omega

private lemma pair_sum (n D a : ℕ) (hcop : Nat.gcd n D = 1) (ha : 0 < a) (han : a < n) :
    (a * D - 1) / n + ((n - a) * D - 1) / n = D - 1 := by
  have hn : 0 < n := by omega
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hcop; omega
    · exact h
  have hndvd : ¬ n ∣ a * D := by
    intro h
    have := Nat.Coprime.dvd_of_dvd_mul_right hcop h
    exact absurd (Nat.le_of_dvd ha this) (by omega)
  set q := a * D / n
  set r := a * D % n
  have hqr : a * D = n * q + r := (Nat.div_add_mod _ _).symm
  have hr : r < n := Nat.mod_lt _ hn
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hndvd
    · exact h
  have hqD : q < D := by
    have : a * D < n * D := Nat.mul_lt_mul_of_pos_right han hD
    by_contra hc
    push Not at hc
    have : n * D ≤ n * q := Nat.mul_le_mul_left _ hc
    omega
  have hb : (n - a) * D = n * (D - q - 1) + (n - r) := by
    have h1 : (n - a) * D + a * D = n * D := by rw [← Nat.add_mul, Nat.sub_add_cancel han.le]
    have h2 : n * (D - q - 1) + n * (q + 1) = n * D := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : n * (q + 1) = n * q + n := by ring
    omega
  have e1 : (a * D - 1) / n = q := by
    have : q * n = n * q := Nat.mul_comm _ _
    have : (q + 1) * n = n * q + n := by ring
    apply Nat.div_eq_of_lt_le
    · rw [hqr]; omega
    · rw [hqr]; omega
  have e2 : ((n - a) * D - 1) / n = D - q - 1 := by
    have : (D - q - 1) * n = n * (D - q - 1) := Nat.mul_comm _ _
    have : (D - q - 1 + 1) * n = n * (D - q - 1) + n := by ring
    apply Nat.div_eq_of_lt_le
    · rw [hb]; omega
    · rw [hb]; omega
  omega

/-- **The count:** `|holoIdx n D| = supGenus n D` when `gcd(n, D) = 1`. -/
theorem length_holoIdx (n D : ℕ) (hn : 0 < n) (hcop : Nat.gcd n D = 1) :
    (holoIdx n D).length = supGenus n D := by
  unfold holoIdx supGenus
  rw [List.length_flatMap]
  simp only [length_holo_j n D _ hn]
  have hS : ((List.range (n - 1)).map fun j' => ((j' + 1) * D - 1) / n).sum =
      ∑ j ∈ Finset.range (n - 1), ((j + 1) * D - 1) / n := by
    rw [Finset.sum_range]
    induction (n - 1) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp
  rw [hS]
  set S := ∑ j ∈ Finset.range (n - 1), ((j + 1) * D - 1) / n
  have h2 : 2 * S = (n - 1) * (D - 1) := by
    have hrefl : ∑ j ∈ Finset.range (n - 1), ((n - 1 - 1 - j + 1) * D - 1) / n = S :=
      Finset.sum_range_reflect (fun j => ((j + 1) * D - 1) / n) (n - 1)
    have hsum : ∑ j ∈ Finset.range (n - 1),
        (((j + 1) * D - 1) / n + ((n - 1 - 1 - j + 1) * D - 1) / n) =
        ∑ _j ∈ Finset.range (n - 1), (D - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
      rw [this]
      exact pair_sum n D (j + 1) hcop (by omega) (by omega)
    rw [Finset.sum_add_distrib, hrefl, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    omega
  omega

end Risch.G5
