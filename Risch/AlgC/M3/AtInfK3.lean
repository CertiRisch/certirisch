import Risch.AlgC.M3.BridgeInf3

/-!
# ADR 0060 stage S4: the curve at infinity over a general `K` (for the bridge's identification)

Milestone 1's `superF_atInf` and `coeff_U_atInf` over `K`: on `yⁿ = f` the curve at infinity is `wⁿ = U` with
`U_m = f_{nE−m}` (`m ≤ nE`), i.e. `U = t^{nE−d}·rev f`. General apart from the curve shape.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma recip_zeroK (k : ℕ) : recip (0 : Poly K) k = 0 := by
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.K.toPoly_recip, CPolynomial.toPoly_zero]
  simp

lemma superF_validK {C : Curve K} {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    C.Valid = true ∧ (C.low.drop 1).all (· == 0) = true ∧ f = -(C.low.getD 0 0) := by
  unfold Risch.GC.K.superF at hf
  split_ifs at hf with hV
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hV
  exact ⟨h1, h2, (Option.some.inj hf).symm⟩

lemma superF_atInfK {C : Curve K} {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    Risch.GC.K.superF C.atInf = some (-(C.atInf.low.getD 0 0)) := by
  obtain ⟨hV, hdrop, -⟩ := superF_validK hf
  have hlen : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  unfold Risch.GC.K.superF
  rw [if_pos]
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [Curve.Valid, Curve.atInf, hn2]
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [Curve.atInf, List.length_drop, List.length_map, List.length_range] at hi
    have hz : C.low.getD (i + 1) 0 = 0 := by
      have hm : C.low[i + 1]'(by omega) ∈ C.low.drop 1 := by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using (List.all_eq_true.1 hdrop) _ hm
    rw [List.getD_eq_getElem?_getD] at hz
    simp [Curve.atInf, hz, recip_zeroK]

/-- **The curve at infinity**: `U = −low₀(C.atInf) = t^{nE−d}·rev f`. -/
lemma atInfK_U {C : Curve K} {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    tp (-(C.atInf.low.getD 0 0)) = X ^ (C.n * C.infExp - f.natDegree) * (tp f).reverse ∧
      f.natDegree ≤ C.n * C.infExp := by
  obtain ⟨hV, -, hf0⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hdk : f.natDegree ≤ C.n * C.infExp := by
    have := Risch.GC.K.natDegree_le_infExp C 0 (by omega)
    rw [hf0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_neg, natDegree_neg]
    simpa using this
  refine ⟨?_, hdk⟩
  have h0 : C.atInf.low.getD 0 0 = recip (C.low.getD 0 0) ((C.n - 0) * C.infExp) := by
    simp [Curve.atInf, List.getD_eq_getElem?_getD, List.getElem?_range (by omega : 0 < C.n)]
  rw [h0, Nat.sub_zero, CPolynomial.toPoly_neg, Risch.GC.K.toPoly_recip]
  ext m
  rw [coeff_neg, finsetSum_coeff, coeff_X_pow_mul', coeff_reverse]
  simp only [coeff_C_mul_X_pow]
  have hfd : (tp f).natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  have hfl : tp (C.low.getD 0 0) = -tp f := by rw [hf0, CPolynomial.toPoly_neg, neg_neg]
  rcases Nat.lt_or_ge (C.n * C.infExp) m with hm | hm
  · rw [Finset.sum_eq_zero fun j hj => by
      rw [if_neg]; have := Finset.mem_range.1 hj; omega]
    rw [neg_zero, if_pos (by omega), hfd, revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Finset.sum_eq_single m (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      if_pos rfl, hfl, coeff_neg, neg_neg]
    split_ifs with hr
    · rw [hfd, revAt_le (by omega)]; congr 1; omega
    · exact coeff_eq_zero_of_natDegree_lt (by rw [hfd]; omega)

/-- **`biInf` over `K`**: the basis `wʲ/t^{a j}` of the curve at infinity. -/
def biInfK (n : ℕ) (a : ℕ → ℕ) : OrderBasis K := ⟨(powBK (K := K) n).num, (List.range n).map fun j => pXK ^ a j⟩

lemma biInfK_elem {E : Curve K} [Fact (Irreducible E.toPolyK)] (a : ℕ → ℕ) (j : Fin E.n) :
    (biInfK (K := K) E.n a).elem E j = yF E ^ (j : ℕ) * ((xF E) ^ a j)⁻¹ := by
  have hjn : (j : ℕ) < E.n := j.2
  have hnum : ∀ k, lget (((biInfK (K := K) E.n a).num.getD j [])) k = if (j : ℕ) = k ∧ k < E.n then 1 else 0 := by
    intro k
    simp only [biInfK, powBK, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjn,
      Option.map_some, Option.getD_some]
    by_cases hk : k < E.n
    · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
      split_ifs <;> simp_all
    · simp [hk]
  have hden : tp (lget ((biInfK (K := K) E.n a).den) j) = X ^ a j := by
    simp only [biInfK, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjn,
      Option.map_some, Option.getD_some]
    rw [CPolynomial.toPoly_pow, show tp (pXK : Poly K) = X from CPolynomial.X_toPoly]
  have hsum : (∑ i ∈ Finset.range E.n, algebraMap (RatFunc K) (FF E) (algebraMap (Polynomial K) (RatFunc K)
        (tp (lget ((biInfK (K := K) E.n a).num.getD j []) i))) * yF E ^ i) = yF E ^ (j : ℕ) := by
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [hnum]; simp [hjn]
    · intro i _ hij
      rw [hnum, if_neg (by omega), CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_range.2 j.2) hj
  rw [OrderBasis.elem, hsum, hden, Risch.GC.K.xF_eq_algebraMap (C := E), map_pow, map_pow,
    IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF E)]

end Risch.AlgC.M3
