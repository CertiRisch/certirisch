import Risch.GC.Div.InfBand

/-!
# Divisors: the G3b statements (ADR 0029, D-S4 and D-S5)

`L_basis` (Hess Thm 5.1 as a certificate) and `L_eq_bot`, assembled from the key lemma's
hypotheses at every listed fibre (`localData_fin`) and at infinity (`localData_inf`).
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

section K4

variable {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma lget_colN (N : Mat) (n j l : ℕ) (hl : l < n) : lget (colN N n j) l = mget N l j := by
  simp [colN, lget, List.getD_eq_getElem?_getD, hl]

/-- K4 entrywise: `Σⱼ N[l][j] S[j][k] = (h δ) [l = k]`. -/
lemma k4_entry {N S : Mat} {n : ℕ} {hd : PQ}
    (hK : meq (mmul N S n n n) ((mid n).map (·.map (hd * ·))) n n = true) (l k : ℕ) (hl : l < n) (hk : k < n) :
    ∑ j ∈ Finset.range n, CPolynomial.toPoly (mget N l j) * CPolynomial.toPoly (mget S j k) =
      if l = k then CPolynomial.toPoly hd else 0 := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq] at hK
  have := congrArg CPolynomial.toPoly (hK l hl k hk)
  have e1 : mget (mmul N S n n n) l k = ((List.range n).map fun t => mget N l t * mget S t k).sum := by
    simp [mget, mmul, List.getD_eq_getElem?_getD, hl, hk]
  have e2 : mget ((mid n).map (·.map (hd * ·))) l k = hd * (if l = k then 1 else 0) := by
    simp [mget, mid, List.getD_eq_getElem?_getD, hl, hk]
  rw [e1, e2, toPoly_list_sum, List.map_map, list_sum_range] at this
  simp only [Function.comp_apply, CPolynomial.toPoly_mul] at this
  rw [this]
  split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]

/-- K4 in the function field: `h · b_k = Σⱼ S[j][k] vⱼ` with `vⱼ = δ⁻¹ Σₗ N[l][j] bₗ`. -/
lemma h_mul_bv {N S : Mat} {h δ : PQ}
    (hK : meq (mmul N S C.n C.n C.n) ((mid C.n).map (·.map (h * δ * ·))) C.n C.n = true)
    (hδ : CPolynomial.toPoly δ ≠ 0) (k : Fin C.n) :
    ιA (CPolynomial.toPoly h) * bv B C k = ∑ j ∈ Finset.range C.n,
      ιA (CPolynomial.toPoly (mget S j k)) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ)) := by
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have key : ∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) * vecL B C (colN N C.n j) =
      ιA (CPolynomial.toPoly h * CPolynomial.toPoly δ) * bv B C k := by
    simp only [vecL, Finset.mul_sum, Algebra.smul_def]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      rw [show (∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) *
          ιA (CPolynomial.toPoly (lget (colN N C.n j) k))) =
          ιA (∑ j ∈ Finset.range C.n, CPolynomial.toPoly (mget N k j) * CPolynomial.toPoly (mget S j k)) by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [lget_colN N C.n j k k.2, map_mul, mul_comm],
        k4_entry hK k k k.2 k.2, if_pos rfl, CPolynomial.toPoly_mul]
    · intro l _ hlk
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [show (∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) *
          ιA (CPolynomial.toPoly (lget (colN N C.n j) l))) =
          ιA (∑ j ∈ Finset.range C.n, CPolynomial.toPoly (mget N l j) * CPolynomial.toPoly (mget S j k)) by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [lget_colN N C.n j l l.2, map_mul, mul_comm],
        k4_entry hK l k l.2 k.2, if_neg (fun e => hlk (Fin.ext e)), map_zero, zero_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, key, map_mul]
  field_simp

end K4

end Risch.GC
