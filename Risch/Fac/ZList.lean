import Risch.Fac.Defs
import Risch.NumField.Bridges
import Risch.NumField.RemMonic
import Risch.GC.Irreducible

/-!
# F1: integer polynomials as lists, bridged to `ℤ[X]`

`toPolyZ` of `ztrim`, `zadd`, `zneg`, `zsub`, `zmul`, `zscale`, `zdivN` (F-D3's helpers), and the
last coefficient of a trimmed list. Used by the Hensel proofs (F-S3).
-/

open Polynomial Risch.NumField

namespace Risch.AlgC

/-- `if` on a true condition (Mathlib's `if_pos` is deprecated on this toolchain). -/
theorem iteP {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]
/-- `if` on a false condition. -/
theorem iteN {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-- `ztrim` drops trailing zeros only: coefficients are unchanged. -/
theorem getD_ztrim (l : List ℤ) (i : ℕ) : (ztrim l).getD i 0 = l.getD i 0 := by
  set Z := (l.reverse.takeWhile (· == 0)).reverse with hZ
  have hsplit : l = ztrim l ++ Z := by
    rw [hZ]; unfold ztrim
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have hz : ∀ x ∈ Z, x = 0 := by
    intro x hx
    rw [hZ, List.mem_reverse] at hx
    simpa using List.mem_takeWhile_imp hx
  conv_rhs => rw [hsplit]
  by_cases hi : i < (ztrim l).length
  · rw [List.getD_append _ _ _ _ hi]
  · rw [not_lt] at hi
    rw [List.getD_append_right _ _ _ _ hi, List.getD_eq_default _ _ hi, List.getD_eq_getElem?_getD]
    cases h : Z[i - (ztrim l).length]? with
    | none => rfl
    | some x => exact (hz x (List.mem_of_getElem? h)).symm

theorem toPolyZ_ztrim (l : List ℤ) : toPolyZ (ztrim l) = toPolyZ l := by
  ext i; rw [coeff_toPolyZ, coeff_toPolyZ, getD_ztrim]

theorem toPolyZ_zadd (f g : List ℤ) : toPolyZ (zadd f g) = toPolyZ f + toPolyZ g := by
  ext i
  rw [zadd, toPolyZ_ztrim, coeff_add, coeff_toPolyZ, coeff_toPolyZ, coeff_toPolyZ, getD_range_map]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; rfl

theorem toPolyZ_zneg (f : List ℤ) : toPolyZ (zneg f) = - toPolyZ f := by
  ext i
  rw [coeff_neg, coeff_toPolyZ, coeff_toPolyZ, zneg]
  by_cases h : i < f.length
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]; rfl

theorem toPolyZ_zsub (f g : List ℤ) : toPolyZ (zsub f g) = toPolyZ f - toPolyZ g := by
  rw [zsub, toPolyZ_zadd, toPolyZ_zneg, sub_eq_add_neg]

theorem toPolyZ_zscale (c : ℤ) (f : List ℤ) : toPolyZ (zscale c f) = C c * toPolyZ f := by
  ext i
  rw [zscale, toPolyZ_ztrim, coeff_C_mul, coeff_toPolyZ, coeff_toPolyZ]
  by_cases h : i < f.length
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]; simp

theorem toPolyZ_zdivN (N : ℤ) (f : List ℤ) (hN : C N ∣ toPolyZ f) :
    C N * toPolyZ (zdivN N f) = toPolyZ f := by
  ext i
  rw [zdivN, toPolyZ_ztrim, coeff_C_mul, coeff_toPolyZ, coeff_toPolyZ]
  have hd : N ∣ f.getD i 0 := by
    rw [← coeff_toPolyZ]; exact (C_dvd_iff_dvd_coeff _ _).1 hN i
  by_cases h : i < f.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some] at hd ⊢
    rw [mul_comm, Int.ediv_mul_cancel hd]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]; simp

theorem toPolyZ_zmul (f g : List ℤ) : toPolyZ (zmul f g) = toPolyZ f * toPolyZ g := by
  unfold zmul
  by_cases he : f.isEmpty || g.isEmpty
  · simp only [he, ↓reduceIte]
    rcases Bool.or_eq_true_iff.1 he with h | h <;>
      simp [List.isEmpty_iff.1 h, toPolyZ]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at he
    have hf : 0 < f.length := List.length_pos_iff.2 he.1
    have hg : 0 < g.length := List.length_pos_iff.2 he.2
    ext k
    rw [toPolyZ_ztrim, coeff_toPolyZ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      getD_range_map]
    split_ifs with hk
    · rw [Risch.GC.list_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_toPolyZ, coeff_toPolyZ]
    · refine (Finset.sum_eq_zero fun i hi => ?_).symm
      rw [Finset.mem_range] at hi
      rw [coeff_toPolyZ, coeff_toPolyZ]
      by_cases hif : i < f.length
      · rw [List.getD_eq_default g 0 (by omega), mul_zero]
      · rw [List.getD_eq_default f 0 (by omega), zero_mul]

/-- A trimmed list has no trailing zero. -/
theorem getLast?_ztrim_ne_zero (l : List ℤ) : ∀ x, (ztrim l).getLast? = some x → x ≠ 0 := by
  intro x hx
  rw [ztrim, List.getLast?_reverse] at hx
  have := List.head?_dropWhile_not (· == 0) l.reverse
  rw [hx] at this
  simpa using this

/-- A list with a nonzero last entry `x` is a polynomial of degree `length − 1` with leading
coefficient `x`. -/
theorem toPolyZ_of_getLast (cs : List ℤ) (x : ℤ) (h : cs.getLast? = some x) (hx : x ≠ 0) :
    (toPolyZ cs).natDegree = cs.length - 1 ∧ (toPolyZ cs).leadingCoeff = x := by
  have hc : (toPolyZ cs).coeff (cs.length - 1) = x := by
    rw [coeff_toPolyZ]
    rw [List.getLast?_eq_getElem?] at h
    simp [List.getD_eq_getElem?_getD, h]
  have hle : (toPolyZ cs).natDegree ≤ cs.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [coeff_toPolyZ, List.getD_eq_default _ _ (by omega)]
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact hx)
  exact ⟨hnd, by rw [leadingCoeff, hnd, hc]⟩

/-- `ztrim` of a list whose polynomial is monic ends in `1`. -/
theorem getLast?_ztrim_of_monic (l : List ℤ) (h : (toPolyZ l).Monic) : (ztrim l).getLast? = some 1 := by
  cases hx : (ztrim l).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hx
    have : toPolyZ l = 0 := by rw [← toPolyZ_ztrim, hx]; simp [toPolyZ]
    rw [this] at h; exact absurd h (by simp)
  | some x =>
    have := (toPolyZ_of_getLast _ x hx (getLast?_ztrim_ne_zero l x hx)).2
    rw [toPolyZ_ztrim, h.leadingCoeff] at this
    rw [this]

end Risch.AlgC
