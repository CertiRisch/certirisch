import Risch.P11b.Spec.LiFromParam

/-!
# P11b: LimitedIntegrateReduce at an exp level (`liReduceExp`, p.248, Cor. 7.2.1)

Helpers:
* `intDegree_sum_le`: `deg(Σ xᵢ) ≤ B` (as `intDegree`) when every nonzero `xᵢ` has degree `≤ B`.
* `not_X_dvd_lcmL`: the lcm of polynomials prime to `t` is prime to `t`.
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `intDegree` of a sum. -/
theorem intDegree_sum_le {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (x : ι → RatFunc k)
    (B : ℤ) (h : ∀ i ∈ s, x i ≠ 0 → (x i).intDegree ≤ B) (hs : ∑ i ∈ s, x i ≠ 0) :
    (∑ i ∈ s, x i).intDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    by_cases hS : ∑ i ∈ s, x i = 0
    · rw [hS, add_zero] at hs ⊢
      exact h a (Finset.mem_insert_self a s) hs
    by_cases hxa : x a = 0
    · rw [hxa, zero_add]
      exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS
    have h1 := RatFunc.intDegree_add_le hS hs
    exact h1.trans (max_le (h a (Finset.mem_insert_self a s) hxa)
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS))

section LcmX

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k] [CharZero k] [DecidableEq k]
  (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- The lcm of polynomials prime to `t` is prime to `t`. -/
theorem not_X_dvd_lcmX (a b : Poly K) (ha : ¬ X ∣ pm φ a) (hb : ¬ X ∣ pm φ b) :
    ¬ X ∣ pm φ (lcmX a b) := by
  have hX := irreducible_X (R := k)
  rw [← valuation_algebraMap_eq_one_iff hX] at ha hb ⊢
  have ha0 : pm φ a ≠ 0 := fun h => by rw [h, map_zero, map_zero] at ha; exact zero_ne_one ha
  have hb0 : pm φ b ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hb; exact zero_ne_one hb
  rw [lcmX, pm_divR, pm_mul, pm_gcdU]
  have hgd : normalize (EuclideanDomain.gcd (pm φ a) (pm φ b)) ∣ pm φ a * pm φ b :=
    (normalize_associated _).dvd.trans ((EuclideanDomain.gcd_dvd_left _ _).trans
      (dvd_mul_right _ _))
  have hg0 : normalize (EuclideanDomain.gcd (pm φ a) (pm φ b)) ≠ 0 :=
    normalize_gcd_ne_zero (F := k) ha0
  rw [val_div_exact hX hg0 hgd, map_mul, map_mul, ha, hb, mul_one, val_normalize hX, val_gcd hX,
    ha, hb, max_self, div_one]

theorem not_X_dvd_lcmL {m : ℕ} (d : Fin m → Poly K) (h : ∀ i, ¬ X ∣ pm φ (d i)) :
    ¬ X ∣ pm φ (lcmL d) := by
  unfold lcmL
  induction (List.finRange m) with
  | nil =>
    simp only [List.foldr_nil, pm_one]
    exact fun h1 => not_isUnit_X (isUnit_of_dvd_one h1)
  | cons j l ih => exact not_X_dvd_lcmX φ _ _ (h j) ih

end LcmX

end Risch.P11b
