import Risch.AlgC.M2.RB.PsiSys
import Risch.Fac.ZCertComplete

/-!
# ADR 0058 part B, stage B2: M2-S12a's assembly

* `blockRow_psiBlock`: every block's row contribution (linear or not) is
  `Σ_{R_j(β)=0} βˡ·Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(β))`;
* `sysRhs_cast`: the right side is `Σ_{R_j(β)=0} β^{l+1}`;
* `checkPsi_roots`: a passing `cs` gives `E(β) = β` at every root (Vandermonde, by Lagrange polynomials);
* M2-S12a `checkPsi_sound'`: `E = id` on the span (ℚ-linearity of `E`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **Every block's row contribution.** -/
theorem blockRow_psiBlock (F : FactorDeliverable) (Ri Rj : PQ) (hmi : Ri.leadingCoeff = 1)
    (hirri : Irreducible (tp Ri)) (hmj : Rj.leadingCoeff = 1) (hirrj : Irreducible (tp Rj))
    (c : List PQ) (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ)
    (hl : l < Rj.natDegree) :
    ((blockRow (psiBlock F Ri Rj) c Ri.natDegree l : ℚ) : Ck) =
      ∑ β ∈ rootsZ Ck Rj, β ^ l * ∑ ρ ∈ rootsZ Ck Ri, psiAt c Ri.natDegree ρ (avgOver ρ β) := by
  have hd1 : 1 ≤ Ri.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hirri.natDegree_pos
  unfold psiBlock
  by_cases h1 : Ri.natDegree ≤ 1
  · rw [if_pos h1]
    exact blockRow_Q Ri Rj (by omega) hmi hmj hirrj c hc l hl
  · rw [if_neg h1]
    have hz := zcertOf_complete Ri hmi hirri
    have h2 : 2 ≤ Ri.natDegree ∧ checkIrrZ Ri (zcertOf Ri) = true := ⟨by omega, hz⟩
    rw [dif_pos h2]
    have := fact_irreducible_of_checkIrrZ Ri h2.1 (zcertOf Ri) h2.2
    exact blockRow_NF F Ri Rj h2.1 hmi hirri (ne_zero_of_lc hmj) c hc l hl

/-- **The right side** `p_{l+1}(R_j)`. -/
theorem sysRhs_cast (Rs : List PQ) (j l : ℕ) (hmj : (Rs.getD j 0).leadingCoeff = 1)
    (hirrj : Irreducible (tp (Rs.getD j 0))) (hl : l < (Rs.getD j 0).natDegree) :
    ((sysRhs Rs j l : ℚ) : Ck) = ∑ β ∈ rootsZ Ck (Rs.getD j 0), β ^ (l + 1) := by
  set Rj := Rs.getD j 0
  have harr : ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff) =
      (List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k := by simp [hmj]
  show ((psGen id ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
    Rj.natDegree (Rj.natDegree + 1))[l + 1]! : Ck) = _
  rw [harr, psGen_Q_cast Rj hmj (Rj.natDegree + 1) (l + 1) (by omega), sum_rootsZ_pow Rj hirrj]


/-- **Vandermonde, by Lagrange polynomials.** If `Σ_{β∈s} βˡ·y(β) = 0` for `l < d` and `|s| ≤ d`, then
`y = 0` on `s`. -/
theorem vandermonde_zero (s : Finset Ck) (d : ℕ) (hs : s.card ≤ d) (y : Ck → Ck)
    (h : ∀ l < d, ∑ β ∈ s, β ^ l * y β = 0) : ∀ β₀ ∈ s, y β₀ = 0 := by
  classical
  intro β₀ hβ₀
  set q : Ck[X] := ∏ β ∈ s.erase β₀, (X - C β)
  have hqdeg : q.natDegree < d := by
    rw [natDegree_prod_of_monic _ _ (fun β _ => monic_X_sub_C β)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have := Finset.card_erase_lt_of_mem hβ₀; omega
  have hsum : ∑ β ∈ s, q.eval β * y β = 0 := by
    have : ∀ β, q.eval β = ∑ l ∈ Finset.range d, q.coeff l * β ^ l := fun β => eval_eq_sum_range' hqdeg β
    simp only [this, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [← mul_zero (q.coeff l), ← h l (Finset.mem_range.1 hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  rw [← Finset.add_sum_erase s _ hβ₀] at hsum
  have hzero : ∑ β ∈ s.erase β₀, q.eval β * y β = 0 := Finset.sum_eq_zero fun β hβ => by
    rw [eval_prod, Finset.prod_eq_zero hβ (by simp), zero_mul]
  rw [hzero, add_zero] at hsum
  have hq0 : q.eval β₀ ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro β hβ
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => (Finset.mem_erase.1 hβ).1 h.symm
  exact (mul_eq_zero.1 hsum).resolve_left hq0


/-- `checkPsi`'s shape facts. -/
lemma checkPsi_shape (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ))
    (hc : checkPsi F Rs cs = true) (i : ℕ) (hi : i < Rs.length) :
    ∀ k < (Rs.getD i 0).natDegree, ((cs.getD i []).getD k 0).natDegree < (Rs.getD i 0).natDegree := by
  simp only [checkPsi, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨-, -⟩, hsh⟩, -⟩ := hc
  intro k hk
  obtain ⟨hlen, hdeg⟩ := hsh i hi
  have hk' : k < (cs.getD i []).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  exact hdeg _ (List.getElem_mem hk')

/-- **A passing `cs` reconstructs every root.** -/
theorem checkPsi_roots (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List PQ))
    (hc : checkPsi F Rs cs = true) (j : ℕ) (hj : j < Rs.length) (β : Ck)
    (hβ : β ∈ rootsZ Ck (Rs.getD j 0)) : reconE Rs cs β = β := by
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hlc : ∀ i < Rs.length, (Rs.getD i 0).leadingCoeff = 1 := fun i hi => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact (hRs _ (hmem i hi)).1
  set Rj := Rs.getD j 0
  have hrow : ∀ l < Rj.natDegree, ∑ β ∈ rootsZ Ck Rj, β ^ l * (reconE Rs cs β - β) = 0 := by
    intro l hl
    have h1 := checkPsi_rows F Rs cs hc j hj l hl
    rw [sysRow_dot] at h1
    have h2 := congrArg (fun q : ℚ => (q : Ck)) h1
    simp only [Rat.cast_sum] at h2
    rw [sysRhs_cast Rs j l (hlc j hj) (hRs _ (hmem j hj)).2 hl] at h2
    rw [Finset.sum_congr rfl (fun i hi => blockRow_psiBlock F _ _ (hlc i (Finset.mem_range.1 hi))
      (hRs _ (hmem i (Finset.mem_range.1 hi))).2 (hlc j hj) (hRs _ (hmem j hj)).2 _
      (checkPsi_shape F Rs cs hc i (Finset.mem_range.1 hi)) l hl)] at h2
    rw [Finset.sum_comm] at h2
    simp only [← Finset.mul_sum] at h2
    have hsplit : ∑ β ∈ rootsZ Ck Rj, β ^ l * (reconE Rs cs β - β) =
        ∑ β ∈ rootsZ Ck Rj, β ^ l * reconE Rs cs β - ∑ β ∈ rootsZ Ck Rj, β ^ (l + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    rw [hsplit]
    unfold reconE
    rw [h2, sub_self]
  have hcard : (rootsZ Ck Rj).card ≤ Rj.natDegree := by
    classical
    rw [rootsZ]
    refine (Multiset.toFinset_card_le _).trans ?_
    refine (card_roots' _).trans ?_
    rw [natDegree_map, CPolynomial.natDegree_toPoly]
  have := vandermonde_zero (rootsZ Ck Rj) Rj.natDegree hcard (fun β => reconE Rs cs β - β) hrow β hβ
  exact sub_eq_zero.1 this

end Risch.AlgC.M2
