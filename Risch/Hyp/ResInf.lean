import Risch.Hyp.Explicit

/-!
# ADR 0011 S2: `resInfQ` is the residue at infinity

For `deg P = d = 2m` even, the run's rational `resInfQ P c` (E3, computed by the recursions
`sqrtSeries` and `invSeries`) is, up to the factor `∓1/√lc`, the residue of `c dx/y` at the two
places over `∞` (`x = t⁻¹`). This file proves that the recursions compute the coefficients of
`S = (1 + e)^{1/2}` and `S⁻¹` (`S(0) = 1`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial

/-! ## The recursions -/

lemma sqrtSeries_length (e : ℕ → ℚ) (n : ℕ) : (sqrtSeries e n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sqrtSeries, ih]

lemma invSeries_length (s : List ℚ) (n : ℕ) : (invSeries s n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invSeries, ih]

lemma sqrtSeries_getD_of_le (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (sqrtSeries e (n + 1)).getD k 0 = (sqrtSeries e n).getD k 0 := by
  rw [sqrtSeries, List.getD_append _ _ _ _ (by rw [sqrtSeries_length]; omega)]

lemma invSeries_getD_of_le (s : List ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries s (n + 1)).getD k 0 = (invSeries s n).getD k 0 := by
  rw [invSeries, List.getD_append _ _ _ _ (by rw [invSeries_length]; omega)]

/-- The stable coefficients of `sqrtSeries`. -/
def sqC (e : ℕ → ℚ) (k : ℕ) : ℚ := (sqrtSeries e k).getD k 0

lemma sqrtSeries_getD (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (sqrtSeries e n).getD k 0 = sqC e k := by
  induction n with
  | zero => rw [Nat.le_zero.mp hk]; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [sqrtSeries_getD_of_le e (by omega), ih (by omega)]
    · rw [show k = n + 1 by omega]; rfl

lemma sqC_succ (e : ℕ → ℚ) (n : ℕ) :
    sqC e (n + 1) = (e (n + 1) -
      ((List.range n).map fun j => sqC e (j + 1) * sqC e (n - j)).sum) / 2 := by
  rw [sqC, sqrtSeries, List.getD_append_right _ _ _ _ (by rw [sqrtSeries_length])]
  rw [sqrtSeries_length, Nat.sub_self, List.getD_cons_zero]
  congr 2
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only []
  rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e (by omega)]

lemma sqC_zero (e : ℕ → ℚ) : sqC e 0 = 1 := rfl

/-- `invSeries` reads `s` only up to index `n`. -/
lemma invSeries_congr {s s' : List ℚ} {n : ℕ} (h : ∀ i ≤ n, s.getD i 0 = s'.getD i 0) :
    invSeries s n = invSeries s' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [invSeries, invSeries, ih (fun i hi => h i (by omega))]
    rw [List.map_congr_left (g := fun j => s'.getD (j + 1) 0 * (invSeries s' n).getD (n - j) 0)
      (fun j hj => by
        rw [List.mem_range] at hj
        show s.getD (j + 1) 0 * _ = s'.getD (j + 1) 0 * _
        rw [h (j + 1) (by omega)])]

lemma invSeries_getD_stable (s : List ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries s n).getD k 0 = (invSeries s k).getD k 0 := by
  induction n with
  | zero => rw [Nat.le_zero.mp hk]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [invSeries_getD_of_le s (by omega), ih (by omega)]
    · rw [show k = n + 1 by omega]

/-- The stable coefficients of the inverse. -/
def tauC (e : ℕ → ℚ) (k : ℕ) : ℚ := (invSeries (sqrtSeries e k) k).getD k 0

lemma invSeries_sqrt_getD (e : ℕ → ℚ) {n k : ℕ} (hk : k ≤ n) :
    (invSeries (sqrtSeries e n) n).getD k 0 = tauC e k := by
  rw [invSeries_getD_stable _ hk, tauC, invSeries_congr (s' := sqrtSeries e k)]
  intro i hi
  rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e hi]

lemma tauC_zero (e : ℕ → ℚ) : tauC e 0 = 1 := rfl

lemma tauC_succ (e : ℕ → ℚ) (n : ℕ) :
    tauC e (n + 1) = -((List.range (n + 1)).map fun j => sqC e (j + 1) * tauC e (n - j)).sum := by
  rw [tauC, invSeries, List.getD_append_right _ _ _ _ (by rw [invSeries_length]),
    invSeries_length, Nat.sub_self, List.getD_cons_zero,
    invSeries_congr (s := sqrtSeries e (n + 1)) (s' := sqrtSeries e n) (fun i hi => by
      rw [sqrtSeries_getD e (by omega), sqrtSeries_getD e hi])]
  rw [List.map_congr_left (g := fun j => sqC e (j + 1) * tauC e (n - j)) (fun j hj => by
    rw [List.mem_range] at hj
    show (sqrtSeries e (n + 1)).getD (j + 1) 0 * (invSeries (sqrtSeries e n) n).getD (n - j) 0 = _
    rw [sqrtSeries_getD e (by omega), invSeries_sqrt_getD e (by omega)])]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ## The series over `C` -/

section Series

variable {C : Type u} [Field C] [CharZero C] (e : ℕ → ℚ)

/-- `S = (1 + e)^{1/2}`, from the recursion. -/
noncomputable def Sq : PowerSeries C := PowerSeries.mk fun k => ((sqC e k : ℚ) : C)

/-- `S⁻¹`, from the recursion. -/
noncomputable def Tau : PowerSeries C := PowerSeries.mk fun k => ((tauC e k : ℚ) : C)

lemma coeff_mul_range (φ ψ : PowerSeries C) (n : ℕ) :
    PowerSeries.coeff n (φ * ψ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k φ * PowerSeries.coeff (n - k) ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma Sq_mul_Tau : Sq (C := C) e * Tau e = 1 := by
  ext n
  rw [coeff_mul_range, PowerSeries.coeff_one]
  rcases n with _ | m
  · simp [Sq, Tau, sqC_zero, tauC_zero]
  · rw [Finset.sum_range_succ', if_neg (by omega)]
    simp only [Sq, Tau, PowerSeries.coeff_mk, sqC_zero, Nat.sub_zero, Rat.cast_one, one_mul]
    rw [tauC_succ, list_sum_range]
    push_cast
    exact add_neg_cancel (∑ x ∈ Finset.range (m + 1), ((sqC e (x + 1) : ℚ) : C) * ((tauC e (m - x) : ℚ) : C))

lemma Sq_sq : Sq (C := C) e ^ 2 =
    PowerSeries.mk fun k => if k = 0 then (1 : C) else ((e k : ℚ) : C) := by
  ext n
  rw [sq, coeff_mul_range, PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [Sq, sqC_zero]
  · rw [if_neg (by omega), Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Sq, PowerSeries.coeff_mk, sqC_zero, Nat.sub_zero, Rat.cast_one, one_mul, mul_one,
      Nat.sub_self]
    have hs := sqC_succ e m
    rw [list_sum_range] at hs
    have : ∀ k ∈ Finset.range m, ((sqC e (k + 1) : ℚ) : C) * ((sqC e (m + 1 - (k + 1)) : ℚ) : C) =
        ((sqC e (k + 1) * sqC e (m - k) : ℚ) : C) := fun k hk => by
      rw [show m + 1 - (k + 1) = m - k by omega]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Rat.cast_sum, hs]
    push_cast
    ring

end Series

end Risch.Hyp
