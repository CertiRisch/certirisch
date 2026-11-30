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


/-! ### `E` is ℚ-linear on the algebraic numbers -/

lemma minpoly_rootsZ (R : PQ) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck)
    (hρ : ρ ∈ rootsZ Ck R) : minpoly ℚ ρ = tp R := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  exact (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact (mem_rootsZ hR0 ρ).1 hρ) hm).symm

/-- Every element of `ℚ(ρ)` is `Σ_{j<d} aⱼ ρʲ`, `d = deg R`. -/
lemma adjoin_rep (R : PQ) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck)
    (hρ : ρ ∈ rootsZ Ck R) (w : Ck) (hw : w ∈ IntermediateField.adjoin ℚ {ρ}) :
    ∃ a : Fin R.natDegree → ℚ, w = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  have hlc : R.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hm
  have hd1 : 1 ≤ R.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  by_cases h2 : 2 ≤ R.natDegree
  · have hP : (nfParams R h2).poly = tp R := nfParams_poly R h2 hlc
    have : Fact (Irreducible (nfParams R h2).poly) := ⟨hP ▸ hirr⟩
    have hρ' : aeval ρ (nfParams R h2).poly = 0 := by rw [hP, aeval_def]; exact (mem_rootsZ hR0 ρ).1 hρ
    obtain ⟨y, hy⟩ := embAtK_surj (nfParams R h2) ρ hρ' ⟨w, hw⟩
    have := congrArg Subtype.val hy
    rw [embAtK_coe, embAt_apply] at this
    exact ⟨y.coord, this.symm⟩
  · have h1 : R.natDegree = 1 := by omega
    set r : ℚ := -R.coeff 0
    have hRr : tp R = X - Polynomial.C r := by
      rw [hm.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly, h1]), ← CPolynomial.coeff_toPoly]
      simp [r, sub_eq_add_neg]
    have hρr : ρ = (r : Ck) := by
      have := (mem_rootsZ hR0 ρ).1 hρ
      rw [hRr] at this
      simpa [eval₂_sub, sub_eq_zero] using this
    subst hρr
    obtain ⟨q, hq⟩ := algebraMap_adjoin_rat_surj (Ck := Ck) r ⟨w, hw⟩
    have hw' : w = (q : Ck) := by
      have := congrArg Subtype.val hq
      simp only at this
      rw [← this, eq_ratCast (algebraMap ℚ _) q]
      exact map_ratCast (algebraMap (IntermediateField.adjoin ℚ {(r : Ck)}) Ck) q
    rw [h1]
    exact ⟨fun _ => q, by simp [hw']⟩

/-- `coordAt` reads a representation below the degree. -/
lemma coordAt_rep (ρ : Ck) (d : ℕ) (hd : d ≤ (minpoly ℚ ρ).natDegree) (hint : IsIntegral ℚ ρ)
    (a : Fin d → ℚ) (k : ℕ) :
    coordAt d ρ (∑ j, (a j : Ck) * ρ ^ (j : ℕ)) k = if hk : k < d then a ⟨k, hk⟩ else 0 := by
  have hex : ∃ b : Fin d → ℚ, ∑ j, (a j : Ck) * ρ ^ (j : ℕ) = ∑ j, (b j : Ck) * ρ ^ (j : ℕ) := ⟨a, rfl⟩
  have hch : Classical.choose hex = a :=
    pow_coeffs_unique ρ d hd hint _ _ (Classical.choose_spec hex).symm
  unfold coordAt
  rw [dite_cond_eq_true (eq_true hex)]
  split_ifs with hk
  · rw [hch]
  · rfl


section Linear

variable (R : PQ) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck R)
include hm hirr hρ

lemma psiAt_rep (c : List PQ) (a : Fin R.natDegree → ℚ) :
    psiAt c R.natDegree ρ (∑ j, (a j : Ck) * ρ ^ (j : ℕ)) =
      ∑ k ∈ Finset.range R.natDegree, cval ρ (c.getD k 0) * ((if hk : k < R.natDegree then a ⟨k, hk⟩ else 0 : ℚ) : Ck) := by
  have hmin := minpoly_rootsZ R hm hirr ρ hρ
  have hint : IsIntegral ℚ ρ := by
    have := minpoly.ne_zero_iff.1 (by rw [hmin]; exact hm.ne_zero); exact this
  unfold psiAt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordAt_rep ρ R.natDegree (by rw [hmin, CPolynomial.natDegree_toPoly]) hint a k]

lemma psiAt_add (c : List PQ) (w₁ w₂ : Ck) (h₁ : w₁ ∈ IntermediateField.adjoin ℚ {ρ})
    (h₂ : w₂ ∈ IntermediateField.adjoin ℚ {ρ}) :
    psiAt c R.natDegree ρ (w₁ + w₂) = psiAt c R.natDegree ρ w₁ + psiAt c R.natDegree ρ w₂ := by
  obtain ⟨a, rfl⟩ := adjoin_rep R hm hirr ρ hρ w₁ h₁
  obtain ⟨b, rfl⟩ := adjoin_rep R hm hirr ρ hρ w₂ h₂
  have hab : ∑ j, (a j : Ck) * ρ ^ (j : ℕ) + ∑ j, (b j : Ck) * ρ ^ (j : ℕ) =
      ∑ j, ((a + b) j : Ck) * ρ ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Rat.cast_add]; ring
  rw [hab, psiAt_rep R hm hirr ρ hρ, psiAt_rep R hm hirr ρ hρ, psiAt_rep R hm hirr ρ hρ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp only [Pi.add_apply, Rat.cast_add, Rat.cast_zero] <;> ring

lemma psiAt_smul (c : List PQ) (q : ℚ) (w : Ck) (hw : w ∈ IntermediateField.adjoin ℚ {ρ}) :
    psiAt c R.natDegree ρ ((q : Ck) * w) = (q : Ck) * psiAt c R.natDegree ρ w := by
  obtain ⟨a, rfl⟩ := adjoin_rep R hm hirr ρ hρ w hw
  have hqa : (q : Ck) * ∑ j, (a j : Ck) * ρ ^ (j : ℕ) = ∑ j, ((q • a) j : Ck) * ρ ^ (j : ℕ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [smul_eq_mul]; ring
  rw [hqa, psiAt_rep R hm hirr ρ hρ, psiAt_rep R hm hirr ρ hρ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [smul_eq_mul]
  ring

lemma psiAt_zero' (c : List PQ) : psiAt c R.natDegree ρ 0 = 0 := by
  have h0 : (0 : Ck) = ∑ j : Fin R.natDegree, (((0 : Fin R.natDegree → ℚ) j : ℚ) : Ck) * ρ ^ (j : ℕ) := by simp
  conv_lhs => rw [h0]
  rw [psiAt_rep R hm hirr ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

end Linear


section Recon

variable (Rs : List PQ) (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List PQ))
include hRs

lemma rootsZ_isAlgebraic (i : ℕ) (hi : i < Rs.length) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck (Rs.getD i 0)) :
    IsAlgebraic ℚ ρ := by
  have hmem : Rs.getD i 0 ∈ Rs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hR := hRs _ hmem
  have hR0 : Rs.getD i 0 ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hR; exact not_irreducible_zero hR.2
  exact ⟨tp (Rs.getD i 0), hR.1.ne_zero, by rw [aeval_def]; exact (mem_rootsZ hR0 ρ).1 hρ⟩

lemma reconE_add (v w : Ck) (hv : IsAlgebraic ℚ v) (hw : IsAlgebraic ℚ w) :
    reconE Rs cs (v + w) = reconE Rs cs v + reconE Rs cs w := by
  unfold reconE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hi' := Finset.mem_range.1 hi
  have hmem : Rs.getD i 0 ∈ Rs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
  rw [avgOver_add ρ v w (rootsZ_isAlgebraic Rs hRs i hi' ρ hρ) hv hw,
    psiAt_add _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ _ _ _ (avgOver_mem_adjoin ρ v) (avgOver_mem_adjoin ρ w)]

lemma reconE_smul (q : ℚ) (v : Ck) (hv : IsAlgebraic ℚ v) :
    reconE Rs cs ((q : Ck) * v) = (q : Ck) * reconE Rs cs v := by
  unfold reconE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hi' := Finset.mem_range.1 hi
  have hmem : Rs.getD i 0 ∈ Rs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
  rw [avgOver_smul ρ v q (rootsZ_isAlgebraic Rs hRs i hi' ρ hρ) hv,
    psiAt_smul _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ _ _ _ (avgOver_mem_adjoin ρ v)]

lemma reconE_zero : reconE Rs cs (0 : Ck) = 0 := by
  unfold reconE
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ρ hρ => ?_
  have hi' := Finset.mem_range.1 hi
  have hmem : Rs.getD i 0 ∈ Rs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
  have h0 : avgOver ρ (0 : Ck) = 0 := by simpa using avgOver_rat ρ 0
  rw [h0, psiAt_zero' _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ]

end Recon

/-- **M2-S12a (new; M-1, the check is sound).** For monic irreducible `Rᵢ` and F2's deliverable
(its factors are monic irreducible over `Kᵢ` with product `R_j`: `FactorSystem.spec`), a passing
`cs` makes `E` the identity on the span of the roots (§4.3's trace argument: for `γ ∈ K_j`,
`Tr_{K_j/ℚ}(γ·E(β_j)) = Σᵢ Σ_c Tr_{Kᵢ/ℚ}(ψᵢ(π_c)·Tr_{S_c}(γ))`; `E(β_j) ∈ K_j` by M2-S8b). Every
nonlinear `Rᵢ`'s block is built (`psiBlock` is not `#[]`): `zcertOf_complete`
(`Fac/ZCertComplete.lean`) makes `checkIrrZ Rᵢ (zcertOf Rᵢ)` pass. -/
theorem checkPsi_sound (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (cs : List (List PQ)) (hc : checkPsi F Rs cs = true)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) :
    reconE Rs cs v = v := by
  have key : ∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)),
      IsAlgebraic ℚ v ∧ reconE Rs cs v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨R, hR, hxR⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR
      have hgd : Rs.getD j 0 = Rs[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [← hgd] at hxR
      exact ⟨rootsZ_isAlgebraic Rs hRs j hj x hxR, checkPsi_roots F Rs hRs cs hc j hj x hxR⟩
    | zero => exact ⟨isAlgebraic_zero, reconE_zero Rs hRs cs⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, by rw [reconE_add Rs hRs cs x y hx.1 hy.1, hx.2, hy.2]⟩
    | smul q x _ hx =>
      have hqx : q • x = (q : Ck) * x := by rw [Rat.smul_def]
      rw [hqx]
      have halg : IsAlgebraic ℚ ((q : Ck) * x) := by
        have := (isAlgebraic_algebraMap (A := Ck) q).mul hx.1; rwa [eq_ratCast] at this
      exact ⟨halg, by rw [reconE_smul Rs hRs cs q x hx.1, hx.2]⟩
  exact (key v hv).2

end Risch.AlgC.M2
