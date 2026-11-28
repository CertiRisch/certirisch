import Risch.G5.Base.DistProd

/-! Moved verbatim from `Risch.G5.SheetInt` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [hp : Fact p.Prime]

/-- A polynomial over `ℚ_p` with integral coefficients is an integral series. -/
lemma intPS_coe (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) : IntPS (P : PowerSeries ℚ_[p]) :=
  fun n => by rw [Polynomial.coeff_coe]; exact h n

/-- Integral polynomials over `ℚ_p`. -/
abbrev IntP (Q : ℚ_[p][X]) : Prop := ∀ i, ‖Q.coeff i‖ ≤ 1

lemma IntP.add {P Q : ℚ_[p][X]} (hP : IntP P) (hQ : IntP Q) : IntP (P + Q) := fun i => by
  rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP i) (hQ i))

lemma IntP.mul {P Q : ℚ_[p][X]} (hP : IntP P) (hQ : IntP Q) : IntP (P * Q) := fun i => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ => ?_
  rw [norm_mul]
  calc ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma intP_C (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) : IntP (Polynomial.C a) := fun i => by
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma intP_one : IntP (1 : ℚ_[p][X]) := by rw [← C_1]; exact intP_C 1 (by simp)

lemma IntP.pow {P : ℚ_[p][X]} (hP : IntP P) : ∀ k : ℕ, IntP (P ^ k)
  | 0 => by rw [pow_zero]; exact intP_one
  | k + 1 => by rw [pow_succ]; exact (IntP.pow hP k).mul hP

lemma intP_X_add_C (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : IntP (X + Polynomial.C x) := fun i => by
  rw [coeff_add, coeff_X, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hx]

lemma intP_sum {ι' : Type*} (s : Finset ι') (F : ι' → ℚ_[p][X]) (h : ∀ i ∈ s, IntP (F i)) :
    IntP (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The shift `a(x + s)` of an integral polynomial by an integral `x` is integral. -/
lemma intP_shift (P : ℚ_[p][X]) (hP : IntP P) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    IntP (P.comp (X + Polynomial.C x)) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  exact intP_sum _ _ fun j _ => (intP_C _ (hP j)).mul ((intP_X_add_C x hx).pow j)

end Risch.G5
