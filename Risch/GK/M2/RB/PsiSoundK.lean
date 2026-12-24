import Risch.GK.M2.RB.PsiSysK
import Risch.Algebraic.Generic.AlgC.M2.RB.PsGen
import Risch.Algebraic.Generic.AlgC.M2.RB.PsiSound

/-!
# ADR 0065 GK group 4 (over a constant field `K`): M2-S12a over `K` (the check is sound)

Port of `Risch/AlgC/M2/RB/PsiSound.lean`'s assembly over `K` (decision 6):
* `blockRowK_psiBlock`: every block's row contribution (linear or not over `K`) is
  `Σ_{R_j(β)=0} βˡ·Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(β))`; a nonlinear `Rᵢ`'s block is built because its presentation passes
  (`PresComplete K`, in place of ℚ's `zcertOf_complete`);
* `sysRhsK_cast`: the right side is `Σ_{R_j(β)=0} β^{l+1}`;
* `checkPsiK_roots`: a passing `cs` gives `E(β) = β` at every root (ℚ's `vandermonde_zero`, generic in `Ck`);
* **`checkPsiK_sound`**: `E = id` on the `K`-span of the roots (`K`-linearity of `E`).

Extra hypothesis: `[PresComplete K]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- `0` as the default. -/
local instance instInhabitedKSnd : Inhabited K := ⟨0⟩

/-- **Every block's row contribution.** -/
theorem blockRowK_psiBlock [PresComplete K] (Ri Rj : Poly K) (hmi : Ri.leadingCoeff = 1)
    (hirri : Irreducible (tp Ri)) (hmj : Rj.leadingCoeff = 1) (hirrj : Irreducible (tp Rj))
    (c : List (Poly K)) (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ)
    (hl : l < Rj.natDegree) :
    algebraMap K Ck (blockRowK (psiBlock Ri Rj) c Ri.natDegree l) =
      ∑ β ∈ rootsZK Ck Rj, β ^ l * ∑ ρ ∈ rootsZK Ck Ri, psiAtK c Ri.natDegree ρ (avgOverF K ρ β) := by
  have hd1 : 1 ≤ Ri.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hirri.natDegree_pos
  unfold psiBlock
  by_cases h1 : Ri.natDegree ≤ 1
  · rw [if_pos h1]
    exact blockRowK_Q Ri Rj (by omega) hmi hmj hirrj c hc l hl
  · rw [if_neg h1]
    have hp : checkPres Ri (ClassCBase.pres Ri) = true :=
      PresComplete.complete Ri hmi hirri
        (le_trans (by omega) (Nat.le_mul_of_pos_right _ Risch.GK.M4.P6.d_pos))
    rw [dif_pos hp]
    exact blockRowK_NF Ri Rj _ hp hmi hirri (ne_zero_of_lcK hmj) c hc l hl

omit [ClassCBase K] in
/-- **The right side** `p_{l+1}(R_j)`. -/
theorem sysRhsK_cast (Rs : List (Poly K)) (j l : ℕ) (hmj : (Rs.getD j 0).leadingCoeff = 1)
    (hirrj : Irreducible (tp (Rs.getD j 0))) (hl : l < (Rs.getD j 0).natDegree) :
    algebraMap K Ck (sysRhsK Rs j l) = ∑ β ∈ rootsZK Ck (Rs.getD j 0), β ^ (l + 1) := by
  have h := psK_cast (Ck := Ck) (Rs.getD j 0) hmj ((Rs.getD j 0).natDegree + 1) (l + 1) (by omega)
  rw [show (psK (Rs.getD j 0) ((Rs.getD j 0).natDegree + 1)).getD (l + 1) 0 =
      (psK (Rs.getD j 0) ((Rs.getD j 0).natDegree + 1))[l + 1]! by rw [Array.getElem!_eq_getD]; rfl] at h
  rw [sysRhsK, h, sum_rootsZK_pow _ hirrj]

/-- `checkPsi`'s shape facts. -/
lemma checkPsiK_shape (Rs : List (Poly K)) (cs : List (List (Poly K)))
    (hc : checkPsi Rs cs = true) (i : ℕ) (hi : i < Rs.length) :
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
theorem checkPsiK_roots [PresComplete K] (Rs : List (Poly K))
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List (Poly K)))
    (hc : checkPsi Rs cs = true) (j : ℕ) (hj : j < Rs.length) (β : Ck)
    (hβ : β ∈ rootsZK Ck (Rs.getD j 0)) : reconEK Rs cs β = β := by
  have hlc : ∀ i < Rs.length, (Rs.getD i 0).leadingCoeff = 1 := fun i hi => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact (hRs _ (getD_mem_of_lt Rs hRs i hi)).1
  set Rj := Rs.getD j 0
  have hrow : ∀ l < Rj.natDegree, ∑ β ∈ rootsZK Ck Rj, β ^ l * (reconEK Rs cs β - β) = 0 := by
    intro l hl
    have h1 := checkPsi_rowsK Rs cs hc j hj l hl
    rw [sysRow_dotK] at h1
    have h2 := congrArg (algebraMap K Ck) h1
    simp only [map_sum] at h2
    rw [sysRhsK_cast Rs j l (hlc j hj) (hRs _ (getD_mem_of_lt Rs hRs j hj)).2 hl] at h2
    rw [Finset.sum_congr rfl (fun i hi => blockRowK_psiBlock _ _ (hlc i (Finset.mem_range.1 hi))
      (hRs _ (getD_mem_of_lt Rs hRs i (Finset.mem_range.1 hi))).2 (hlc j hj)
      (hRs _ (getD_mem_of_lt Rs hRs j hj)).2 _
      (checkPsiK_shape Rs cs hc i (Finset.mem_range.1 hi)) l hl)] at h2
    rw [Finset.sum_comm] at h2
    simp only [← Finset.mul_sum] at h2
    have hsplit : ∑ β ∈ rootsZK Ck Rj, β ^ l * (reconEK Rs cs β - β) =
        ∑ β ∈ rootsZK Ck Rj, β ^ l * reconEK Rs cs β - ∑ β ∈ rootsZK Ck Rj, β ^ (l + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    rw [hsplit]
    unfold reconEK
    rw [h2, sub_self]
  have hcard : (rootsZK Ck Rj).card ≤ Rj.natDegree := by
    classical
    rw [rootsZK]
    refine (Multiset.toFinset_card_le _).trans ?_
    refine (card_roots' _).trans ?_
    rw [natDegree_map, CPolynomial.natDegree_toPoly]
  have := Risch.AlgC.M2.vandermonde_zero (rootsZK Ck Rj) Rj.natDegree hcard
    (fun β => reconEK Rs cs β - β) hrow β hβ
  exact sub_eq_zero.1 this

/-- **M2-S12a over `K`, `checkPsiK_sound`.** For monic irreducible `Rᵢ` over `K` and the run's factorization over
each `Kᵢ`, a passing `cs` makes `E` (relative to `K`) the identity on the `K`-span of the roots. -/
theorem checkPsiK_sound [PresComplete K] (Rs : List (Poly K))
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (cs : List (List (Poly K))) (hc : checkPsi Rs cs = true) (v : Ck)
    (hv : v ∈ Submodule.span K (⋃ R ∈ Rs, (rootsZK Ck R : Set Ck))) :
    reconEK Rs cs v = v := by
  have key : ∀ v ∈ Submodule.span K (⋃ R ∈ Rs, (rootsZK Ck R : Set Ck)),
      IsAlgebraic K v ∧ reconEK Rs cs v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨R, hR, hxR⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR
      have hgd : Rs.getD j 0 = Rs[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [← hgd] at hxR
      have hR' := hRs _ (getD_mem_of_lt Rs hRs j hj)
      exact ⟨(isIntegral_of_rootsZK _ hR'.1 hR'.2 x hxR).isAlgebraic,
        checkPsiK_roots Rs hRs cs hc j hj x hxR⟩
    | zero => exact ⟨isAlgebraic_zero, reconEK_zero Rs hRs cs⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, by rw [reconEK_add Rs hRs cs x y hx.1 hy.1, hx.2, hy.2]⟩
    | smul q x _ hx =>
      have hqx : q • x = algebraMap K Ck q * x := Algebra.smul_def q x
      rw [hqx]
      exact ⟨(isAlgebraic_algebraMap q).mul hx.1, by rw [reconEK_smul Rs hRs cs q x hx.1, hx.2]⟩
  exact (key v hv).2

end Risch.GK.M2
