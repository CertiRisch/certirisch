import Risch.G5.Base.RootSep
import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Risch.G5.HoloCount
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant
import Risch.GC.Places.Ideal

/-! Moved verbatim from `Risch.G5.PSInt` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma IntPS.mul {F G : PowerSeries ℚ_[p]} (hF : IntPS F) (hG : IntPS G) : IntPS (F * G) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ => ?_
  rw [norm_mul]
  calc ‖PowerSeries.coeff ij.1 F‖ * ‖PowerSeries.coeff ij.2 G‖ ≤ 1 * 1 :=
        mul_le_mul (hF _) (hG _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma IntPS.add {F G : PowerSeries ℚ_[p]} (hF : IntPS F) (hG : IntPS G) : IntPS (F + G) := fun n => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF n) (hG n))

lemma intPS_one : IntPS (1 : PowerSeries ℚ_[p]) := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

lemma IntPS.pow {F : PowerSeries ℚ_[p]} (hF : IntPS F) : ∀ k : ℕ, IntPS (F ^ k)
  | 0 => by rw [pow_zero]; exact intPS_one
  | k + 1 => by rw [pow_succ]; exact (IntPS.pow hF k).mul hF

lemma intPS_sum {ι' : Type*} (s : Finset ι') (F : ι' → PowerSeries ℚ_[p]) (h : ∀ i ∈ s, IntPS (F i)) :
    IntPS (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An element of norm `≤ 1` as a `p`-adic integer. -/
def toZp (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, h⟩

@[simp] lemma coe_toZp (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ((toZp x h : ℤ_[p]) : ℚ_[p]) = x := rfl

@[simp] lemma algebraMap_toZp (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ι (toZp x h) = x := rfl

/-- An integral series over `ℚ_p` as a series over `ℤ_p`. -/
noncomputable def liftZ (F : PowerSeries ℚ_[p]) (h : IntPS F) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n => toZp (PowerSeries.coeff n F) (h n)

lemma map_liftZ (F : PowerSeries ℚ_[p]) (h : IntPS F) : PowerSeries.map ι (liftZ F h) = F := by
  ext n
  rw [PowerSeries.coeff_map, liftZ, PowerSeries.coeff_mk, algebraMap_toZp]

lemma intPS_map (G : PowerSeries ℤ_[p]) : IntPS (PowerSeries.map ι G) := fun n => by
  rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff n G).2

lemma map_ι_injective : Function.Injective (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) :=
  PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])

/-- An integral polynomial over `ℚ_p` as a polynomial over `ℤ_p`. -/
noncomputable def liftZP (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) : ℤ_[p][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (toZp (P.coeff i) (h i))

lemma coeff_liftZP' (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) (n : ℕ) :
    (liftZP P h).coeff n = toZp (P.coeff n) (h n) := by
  simp only [liftZP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range, not_lt] at hn
    apply (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
    rw [algebraMap_toZp, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma map_liftZP (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) : (liftZP P h).map ι = P := by
  ext n
  rw [Polynomial.coeff_map, coeff_liftZP', algebraMap_toZp]

lemma coeff_liftZP (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) (i : ℕ) :
    ι ((liftZP P h).coeff i) = P.coeff i := by
  rw [← Polynomial.coeff_map, map_liftZP]

/-- **The branch is integral:** `Yⁿ = F` (`F` integral) and `Y(0)` a unit with `p ∤ n`. -/
theorem intPS_branch (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) (F Y : PowerSeries ℚ_[p]) (hF : IntPS F)
    (hY : Y ^ n = F) (hY0 : ‖PowerSeries.constantCoeff Y‖ = 1) : IntPS Y := by
  set η : ℤ_[p] := toZp (PowerSeries.constantCoeff Y) (le_of_eq hY0)
  have hηu : IsUnit η := PadicInt.isUnit_iff.2 hY0
  have hnu : IsUnit (n : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    have h1 := PadicInt.norm_le_one (n : ℤ_[p])
    have h2 : ¬ ‖((n : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hpn
    push_cast at h2
    exact le_antisymm h1 (not_lt.1 h2)
  have h0 : PowerSeries.constantCoeff (liftZ F hF) = η ^ n := by
    apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftZ, PowerSeries.coeff_mk,
      algebraMap_toZp]
    simp only [η, algebraMap_toZp]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← map_pow, hY]
  obtain ⟨YZ, hYZ, hYZ0⟩ := exists_branch_n n (liftZ F hF) η h0 (hnu.mul (hηu.pow _))
  have heq : PowerSeries.map ι YZ = Y := by
    refine pow_eq_pow_unique n hn _ _ ?_ ?_ ?_
    · rw [← map_pow, hYZ, map_liftZ, hY]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hYZ0]; rfl
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hYZ0]
      intro h0
      have : ‖PowerSeries.constantCoeff Y‖ = 0 := by
        rw [show PowerSeries.constantCoeff Y = ι η from rfl, h0, norm_zero]
      rw [hY0] at this; exact one_ne_zero this
  rw [← heq]
  exact intPS_map YZ

end Risch.G5
