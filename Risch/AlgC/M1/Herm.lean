import Risch.AlgC.M1.Lin
import Risch.GCInt.Herm

/-!
# ADR 0054 stage P4 (M1⁰): Hermite reduction on the power basis (M1-D11, M1-D12, M1-S7)

M1-D11 `derivOf`: on `yⁿ = T` the power basis has `yⁱ′ = (i T′/(nT))·yⁱ`, so ADR 0032's derivative
witness is `E = nT`, `M = diag(i T′)`; `checkDeriv_derivOf` shows it passes (`leqN_of_yval`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **M1-D11. The derivative matrix of the power basis** (`yᵢ′ = (i T′/(nT))·yⁱ`: diagonal;
ADR 0032's `DerivW` with `E = nT`), computed. -/
def derivOf (C : Curve) : DerivW :=
  match superF C with
  | some T => ⟨pC (C.n : ℚ) * T, (List.range C.n).map fun (i : ℕ) => (List.range C.n).map fun (k : ℕ) =>
      if i = k then pC ((i : ℕ) : ℚ) * CPolynomial.derivative T else 0⟩
  | none => default

section D

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma yval_single (j : ℕ) (q : PQ) (u : List PQ) (N : ℕ) (hu : u.length ≤ N) (hj : j < N)
    (h : ∀ i < N, lget u i = if i = j then q else 0) : yval C u = ιA (tp q) * yF C ^ j := by
  rw [yval_eq_sum C u N hu, Finset.sum_eq_single j]
  · rw [h j hj, if_pos rfl]
  · intro i hi hij; rw [h i (Finset.mem_range.1 hi), if_neg hij, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h'; exact absurd (Finset.mem_range.2 hj) h'

end D

lemma lget_fL {C : Curve} {T : PQ} (hT : superF C = some T) (j : ℕ) :
    lget (fL C) j = if j = 0 then -T else if j = C.n then 1 else 0 := by
  obtain ⟨hV, hdrop, hT0⟩ := superF_valid hT
  have hlen : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  unfold fL lget
  by_cases hj : j < C.n
  · rw [List.getD_append _ _ _ _ (by omega)]
    by_cases h0 : j = 0
    · subst h0; rw [if_pos rfl, hT0, neg_neg]
    · rw [if_neg h0, if_neg (by omega)]
      have hm : C.low[j]'(by omega) ∈ C.low.drop 1 := by
        rw [List.mem_iff_getElem]; exact ⟨j - 1, by simp; omega, by simp; congr 1; omega⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using (List.all_eq_true.1 hdrop) _ hm
  · rw [List.getD_append_right _ _ _ _ (by omega), hlen, if_neg (by omega)]
    by_cases hjn : j = C.n
    · subst hjn; simp
    · rw [if_neg hjn, List.getD_eq_default _ _ (by simp; omega)]

lemma length_ldy_le (u : List PQ) : (ldy u).length ≤ u.length := by
  simp [ldy]

/-- `checkDeriv_derivOf` from its inputs (ADR 0060 S3: generalized in place). -/
theorem checkDeriv_derivOf_of {C : Curve} {T : PQ} (hT : superF C = some T) (hTd : 1 ≤ T.natDegree)
    [Fact (Irreducible C.toPolyK)] :
    checkDeriv C (powB C.n) (derivOf C) = true := by
  obtain ⟨hV, -, -⟩ := superF_valid hT
  have hv : C.low.length = C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hT0 : tp T ≠ 0 := by
    intro h0; have h1 := hTd; rw [CPolynomial.natDegree_toPoly, h0] at h1; simp at h1
  have hd1 : CPolynomial.derivative (1 : PQ) = 0 := CPolynomial.toPoly_injective (by
    rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_one, Polynomial.derivative_one,
      CPolynomial.toPoly_zero])
  have hdneg : CPolynomial.derivative (-T) = -CPolynomial.derivative T := CPolynomial.toPoly_injective (by
    rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_neg, CPolynomial.toPoly_neg, Polynomial.derivative_neg,
      CPolynomial.derivative_toPoly])
  have hD : derivOf C = ⟨pC (C.n : ℚ) * T, (List.range C.n).map fun (i : ℕ) => (List.range C.n).map fun (k : ℕ) =>
      if i = k then pC ((i : ℕ) : ℚ) * CPolynomial.derivative T else 0⟩ := by simp [derivOf, hT]
  have hmget : ∀ i k, i < C.n → k < C.n → mget (derivOf C).M i k =
      if i = k then pC ((i : ℕ) : ℚ) * CPolynomial.derivative T else 0 := by
    intro i k hi hk
    rw [hD]
    simp only [mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
  have hlen : (powB C.n).num.length = C.n := by simp [powB]
  have hdlen : (powB C.n).den.length = C.n := by simp [powB]
  -- the pieces' values
  have hfx : yval C (ldx (fL C)) = algebraMap ℚ[X] (FF C) (tp (-CPolynomial.derivative T)) := by
    rw [yval_single 0 (-CPolynomial.derivative T) _ (C.n + 1) (by simp [ldx, fL, hv]) (by omega)
      (fun i _ => by
        rw [lget_ldx, lget_fL hT]
        by_cases h0 : i = 0
        · rw [if_pos h0, if_pos h0, hdneg]
        · rw [if_neg h0, if_neg h0]
          split_ifs
          · exact hd1
          · exact CPolynomial.derivative_zero)]
    simp
  have hfy : yval C (ldy (fL C)) = algebraMap ℚ[X] (FF C) (tp (pC (C.n : ℚ))) * yF C ^ (C.n - 1) := by
    refine yval_single (C.n - 1) (pC (C.n : ℚ)) _ (C.n + 1) (by simp [ldy, fL, hv]) (by omega) fun i _ => ?_
    rw [lget_ldy, lget_fL hT]
    by_cases hi : i = C.n - 1
    · subst hi; rw [if_neg (by omega), if_pos (by omega), if_pos rfl, mul_one,
        show C.n - 1 + 1 = C.n by omega]
    · rw [if_neg (by omega), if_neg hi]
      split_ifs <;> first | omega | simp
  have hE : pC (C.n : ℚ) * T ≠ 0 := by
    intro h0
    have := congrArg CPolynomial.toPoly h0
    rw [CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, CPolynomial.toPoly_zero, mul_eq_zero,
      Polynomial.C_eq_zero] at this
    rcases this with h1 | h1
    · exact (by exact_mod_cast (by omega : C.n ≠ 0) : (C.n : ℚ) ≠ 0) h1
    · exact hT0 h1
  unfold checkDeriv
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨hV, hlen⟩, hdlen⟩, by rw [hD]; exact hE⟩, fun j hj => ⟨?_, decide_eq_true (length_powB_num C.n j hj).le⟩⟩,
    fun i hi => ?_⟩
  · rw [lget_powB_den _ _ hj]; exact one_ne_zero
  · have hyr : ∀ u, (yreduce C.n C.low u).length = C.n := fun u => by simp [yreduce]
    refine leqN_of_yval hv (hyr _).le (hyr _).le ?_
    rw [yval_yreduce C hv, yval_yreduce C hv]
    have hNx : yval C (ldx ((powB C.n).num.getD i [])) = 0 := by
      rw [yval_eq_sum C _ C.n (by simp only [ldx, List.length_map]; exact (length_powB_num C.n i hi).le)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lget_ldx, lget_powB_num _ _ _ hi]
      split_ifs
      · rw [hd1, CPolynomial.toPoly_zero, map_zero, zero_mul]
      · rw [CPolynomial.derivative_zero, CPolynomial.toPoly_zero, map_zero, zero_mul]
    have hNy : yval C (ldy ((powB C.n).num.getD i [])) * yF C =
        algebraMap ℚ[X] (FF C) (tp (pC (i : ℚ))) * yF C ^ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [yval_eq_sum C _ C.n (le_trans (length_ldy_le _) (length_powB_num C.n 0 hi).le)]
        rw [Finset.sum_eq_zero fun j _ => by
          rw [lget_ldy, lget_powB_num _ _ _ hi, if_neg (by omega), mul_zero, CPolynomial.toPoly_zero,
            map_zero, zero_mul]]
        simp [pC]
      · rw [yval_single (i - 1) (pC (i : ℚ)) _ C.n (le_trans (length_ldy_le _) (length_powB_num C.n i hi).le)
          (by omega) (fun j _ => by
            rw [lget_ldy, lget_powB_num _ _ _ hi]
            by_cases hj : j = i - 1
            · rw [if_pos ⟨by omega, by omega⟩, if_pos hj, mul_one, show j + 1 = i by omega]
            · rw [if_neg (by omega), if_neg hj, mul_zero]), mul_assoc, ← pow_succ,
          Nat.sub_add_cancel hi0]
    have hsum : ∑ k ∈ Finset.range C.n, yval C (lscale (mget (derivOf C).M i k *
        denExcept (powB C.n) C.n k) ((powB C.n).num.getD k [])) =
        algebraMap ℚ[X] (FF C) (tp (pC (i : ℚ) * CPolynomial.derivative T)) * yF C ^ i := by
      rw [Finset.sum_eq_single i]
      · rw [yval_lscale, yval_powB_num i hi, hmget i i hi hi, if_pos rfl, CPolynomial.toPoly_mul,
          toPoly_denExcept_powB, mul_one]
      · intro k hk hki
        rw [yval_lscale, hmget i k hi (Finset.mem_range.1 hk), if_neg (Ne.symm hki), zero_mul,
          CPolynomial.toPoly_zero, map_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_range.2 hi) h'
    have hyn := yF_pow_n (C := C) hT
    rw [yval_lscale, yval_ladd, yval_lmul, yval_ladd, yval_lscale, yval_lscale, yval_lscale, yval_lmul,
      yval_lscale, yval_lmul, yval_lsum, hsum, hfy, hfx, hNx, lget_powB_den _ _ hi, hd1, neg_zero]
    rw [hD]
    simp only [CPolynomial.toPoly_mul, toPoly_denExcept_powB, CPolynomial.toPoly_neg, CPolynomial.toPoly_one,
      CPolynomial.toPoly_zero, map_mul, map_neg, map_one, map_zero, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul]
    have hT' : algebraMap ℚ[X] (FF C) (tp T) = yF C ^ (C.n - 1) * yF C := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hyn]
    linear_combination (algebraMap ℚ[X] (FF C) (tp (pC (C.n : ℚ))) *
        algebraMap ℚ[X] (FF C) (tp (CPolynomial.derivative T)) * yF C ^ (C.n - 1)) * hNy +
      (algebraMap ℚ[X] (FF C) (tp (pC (C.n : ℚ))) * algebraMap ℚ[X] (FF C) (tp (CPolynomial.derivative T)) *
        yval C (ldy ((powB C.n).num.getD i []))) * hT'



theorem checkDeriv_derivOf (C : Curve) (h : superM1 C = true) :
    checkDeriv C (powB C.n) (derivOf C) = true := by
  obtain ⟨T, hT, -⟩ := squarefree_of_superM1 h
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C h)⟩
  obtain ⟨T', hT', -, hd2, -⟩ := infData_facts h
  rw [hT] at hT'; obtain rfl := Option.some.inj hT'
  exact checkDeriv_derivOf_of hT (by omega)
end Risch.AlgC.M1
