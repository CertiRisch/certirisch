import Risch.GC.C6c5.RunOk

/-!
# ADR 0065 C6c-5 (part 3): S1 `integrateMC1_holds` (signed text, draft v2)

Statement and docstring verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). The proof is
`integrateMC0_holds`'s (C6c-2-S10): the tail by `tail_holds`, the rational block by `ratBlock_ne` (generic in the
lift and the multiplicities, so it covers `prinOfC` on `N·m₁`), a `Kᵢ` block by `blockK_ne` through
`rbFactorC1_ok` (`rbAt1_entry`). The block constants (`g/(m·N)`) do not enter `Holds`' side conditions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open scoped Differential Risch

local instance instFactMonicD5H (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Entry

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **In the final branch, one coordinate of a nonlinear factor** (`rbAt_entry` for `rbAtC1`): the log argument
`usOf[k]` meets the block conditions at every root of `Rᵢ` and has at most `n` numerator rows. -/
theorem rbAt1_entry {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false)
    (hnp : (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false)
    (k : ℕ) (hk : k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) :
    R.kx ρ ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).usOf.getD k default).den ≠ 0 ∧
      R.eval ρ ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).usOf.getD k default) ≠ 0 ∧
      ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).usOf.getD k default).num.length ≤ inp.C.n := by
  unfold rbAtC1 at hno hnp ⊢
  dsimp only at hno hnp ⊢
  rw [dite_eq_left hi] at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hρ' := aeval_resFieldC hi h2 hρ
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1 = o at hno hnp ⊢
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -, -, -, Nl, hpc⟩ := rbFactorC1_ok hA hn hl hd i hi hc.1 ho
      obtain ⟨hlenD, Bs, mcs, hsF⟩ := suppFacts_resDivCK hC hA hd i hi h2 hr Nl
      have hkD : k < mDs.length := by rw [hlenD]; exact hk
      obtain ⟨pc, hpc, hu⟩ := hpc k hkD
      simp only [RBOut.usOf]
      rw [hu]
      exact blockK_ne _ _ hsF _ pc hpc R ρ hρ'
    · simp [RBOut.isNoOrder] at hno
    · simp [RBOut.isNotPrin] at hnp
  · exact absurd h2 (by omega)
  · simp [RBOut.isNoOrder] at hno

end Entry

section Run

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **C6c-5-S1 `integrateMC1_holds`** (soundness of `integral`; `integrateMC0_holds` with general `N`, as P8). -/
theorem integrateMC1_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC1 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  classical
  unfold integrateMC1 at h
  by_cases hv : inp.C.Valid = false
  · rw [dite_eq_left hv] at h; cases h
  rw [dite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [dite_eq_left hd] at h; cases h
  rw [dite_eq_right hd] at h
  split at h
  swap
  · cases h
  rename_i B mc Bi mci δ hacc
  by_cases hA : AC.checkAccept inp.C B mc Bi mci δ = true
  swap
  · rw [dite_eq_right hA] at h; cases h
  rw [dite_eq_left hA] at h
  by_cases hn : 2 ≤ inp.C.n
  swap
  · rw [dite_eq_right hn] at h; cases h
  rw [dite_eq_left hn] at h
  by_cases hl : inp.C.low.length = inp.C.n
  swap
  · rw [dite_eq_right hl] at h; cases h
  rw [dite_eq_left hl] at h
  by_cases hg : (C5c.genusC δ != 0) = true
  swap
  · rw [ite_eq_right hg] at h; cases h
  rw [ite_eq_left hg] at h
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have hC : CHyp inp.C := chyp_of_accept hA hn hl
  split_ifs at h with hz hr
  · -- zero residues: S2 in `L`
    obtain ⟨hb, hden, hval⟩ := rf_holds R hC hA hd a h
    refine ⟨fun b hb' => ?_, hden, fun b hb' => ?_, ?_⟩
    · rw [hb] at hb'; cases hb'
    · rw [hb] at hb'; cases hb'
    · rw [hb, List.map_nil, List.sum_nil, add_zero]; exact hval
  · -- all residues rational
    unfold ratBranchC1 at h
    dsimp only at h
    split at h
    · cases h
    rename_i m s Δ hrs
    split at h
    · cases h
    split at h
    · cases h
    split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i pc hpc
    split at h
    · rename_i a' ha'
      cases h
      obtain ⟨hk, he⟩ := ratBlock_ne hC hA hd hr hrs _ _ pc hpc R
      refine tail_holds hC hA hd _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_) a' ha'
      · rw [List.mem_singleton] at hb
        subst hb
        rw [toPoly_pX]
        exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
      · rw [List.mem_singleton] at hb
        subst hb
        rw [rootsZ_pX, Finset.mem_singleton] at hρ
        subst hρ
        rw [List.mem_singleton] at hcu
        subst hcu
        exact ⟨hk, he⟩
      · rw [List.mem_singleton] at hb
        subst hb
        rw [List.mem_singleton] at hcu
        subst hcu
        show ((List.range inp.C.n).map _).length ≤ inp.C.n
        rw [List.length_map, List.length_range]
    · cases h
    · cases h
  · -- the `Kᵢ` log part
    unfold rbBranchC1 at h
    dsimp only at h
    rcases hp : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
    · rw [hp] at h; cases h
    rw [hp] at h
    dsimp only at h
    by_cases hno : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).any RBOut.isNoOrder
    · rw [ite_eq_left hno] at h; cases h
    rw [ite_eq_right hno] at h
    by_cases hnp : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).any RBOut.isNotPrin
    · rw [ite_eq_left hnp] at h; cases h
    rw [ite_eq_right hnp] at h
    split at h
    swap
    · cases h
    swap
    · cases h
    rename_i a' ha'
    cases h
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    have hout : ∀ i, i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false ∧ (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false := fun i hi => by
      have hm : rbAtC1 inp B mc Bi mci δ hA hn hl hd i ∈ (List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
          (rbAtC1 inp B mc Bi mci δ hA hn hl hd) := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    have hspec := (resFactorsC_spec inp.C B mc (remC inp B mc)).2
    -- an entry of a block is a coordinate's log argument
    have hcu_of : ∀ b ∈ logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.mOf)
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.NOf)
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.gsOf)
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map
          RBOut.usOf),
        ∃ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
          2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ∧
          b.1 = (C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∧
          ∀ cu ∈ b.2, ∃ k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree,
            cu.2 = (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).usOf.getD k default := by
      intro b hb
      obtain ⟨i, hi, hb⟩ := List.mem_filterMap.1 hb
      have hi' := List.mem_range.1 hi
      split_ifs at hb with h2
      cases hb
      refine ⟨i, hi', h2, rfl, fun cu hcu => ?_⟩
      unfold logEntries at hcu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
      refine ⟨k, List.mem_range.1 hk, ?_⟩
      dsimp only
      congr 1
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_map, List.getElem_range]
    refine tail_holds hC hA hd _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_) a' ha'
    · obtain ⟨i, hi, -, hb1, -⟩ := hcu_of b hb
      rw [hb1]
      have hmem : (C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
          C6a.resFactorsC inp.C B mc (remC inp B mc) := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact hspec _ hmem
    · obtain ⟨i, hi, h2, hb1, hcu'⟩ := hcu_of b hb
      obtain ⟨k, hk, hck⟩ := hcu' cu hcu
      rw [hb1] at hρ
      rw [hck]
      obtain ⟨h1, h2', -⟩ := rbAt1_entry hC hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ
      exact ⟨h1, h2'⟩
    · obtain ⟨i, hi, h2, -, hcu'⟩ := hcu_of b hb
      obtain ⟨k, hk, hck⟩ := hcu' cu hcu
      rw [hck]
      obtain ⟨ρ, hρ⟩ := exists_mem_rootsZ (Ck := Ck) (le_trans (by norm_num) h2)
      exact (rbAt1_entry hC hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ).2.2

end Run

end Risch.GC.C6c.D5
