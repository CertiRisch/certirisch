import Risch.GC.C6c5.SoundRB

/-!
# ADR 0065 C6c-5 (part 3): S2 `integrateMC1_sound` (signed text, draft v2)

Statement and docstring verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). The proof is
`integrateMC0_sound`'s (C6c-6-S13) with `N`: `integral` by S1; `notElementary` from C4b on a residue-free integrand
(`notElem_of_rf`), the ℚ degree gate (`ratGate`), `prinOfC = none` at `N·m₁` (`prinOfC_mul_isSome`: S9 on the torsion
of `torsion_of_elementary_CQ`), C4b on the ℚ remainder (`ratTail1_residueFree`), a `Kᵢ` factor's `notPrin`
(`rbAt1_ne_notPrin`), C4b on the `Kᵢ` remainder (`rbTail1_residueFree`); `refused` trivially.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

local instance instFactMonicD5S (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Run

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **C6c-5-S2 `integrateMC1_sound`** (every answer holds in every realization; `integrateMC0_sound`'s form). The
`notElementary` exits: the degree gates (C6c-6 S8/S9/S10 and `deg_divOf`, as at genus 0); `prinOfC = none` at
`N·m` (S9 with C6c-6's `torsion_of_elementary_CQ`/`_CK`, then `prinOfC_complete`); C4b on the remainders (C6c-6). -/
theorem integrateMC1_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC1 inp).Holds R := by
  classical
  rcases hres : integrateMC1 inp with a | _ | why
  · exact integrateMC1_holds inp Ck L R a hres
  swap
  · trivial
  show ¬ HasElementaryIntegralAnyConstants L R.gVal
  intro hel
  unfold integrateMC1 at hres
  by_cases hv : inp.C.Valid = false
  · rw [dite_eq_left hv] at hres; cases hres
  rw [dite_eq_right hv] at hres
  by_cases hd : inp.den = 0
  · rw [dite_eq_left hd] at hres; cases hres
  rw [dite_eq_right hd] at hres
  split at hres
  swap
  · cases hres
  rename_i B mc Bi mci δ hacc
  by_cases hA : AC.checkAccept inp.C B mc Bi mci δ = true
  swap
  · rw [dite_eq_right hA] at hres; cases hres
  rw [dite_eq_left hA] at hres
  by_cases hn : 2 ≤ inp.C.n
  swap
  · rw [dite_eq_right hn] at hres; cases hres
  rw [dite_eq_left hn] at hres
  by_cases hl : inp.C.low.length = inp.C.n
  swap
  · rw [dite_eq_right hl] at hres; cases hres
  rw [dite_eq_left hl] at hres
  by_cases hg : (C5c.genusC δ != 0) = true
  swap
  · rw [ite_eq_right hg] at hres; cases hres
  rw [ite_eq_left hg] at hres
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have hC : CHyp inp.C := chyp_of_accept hA hn hl
  split_ifs at hres with hz hr
  · -- E1: zero residues
    exact notElem_of_rf hC hA hd hres R (residueFree_of_resZeroC hC hA hd hz R) hel
  · -- all residues rational
    unfold ratBranchC1 at hres
    dsimp only at hres
    split at hres
    · cases hres
    rename_i m s Δ hrs
    split at hres
    · -- E2
      rename_i hdeg
      have h := ratGate hC hA hd hr hrs R hel
      simp [h] at hdeg
    split at hres
    · cases hres
    rename_i Bs mcs hf
    split at hres
    swap
    · cases hres
    rename_i hcs
    split at hres
    swap
    · cases hres
    rename_i hfl
    have := (C6a.checkFlat_sound _ _ hfl).1
    have : Fact (Irreducible (CM.mapC ((Srch.embOf _ _ hfl).comp (algebraMap ℚ (NF Qi))) inp.C).toPolyK) :=
      ⟨irr_mapC_of_accept _ hA⟩
    split at hres
    swap
    · cases hres
    rename_i hbase
    split at hres
    · cases hres
    rename_i N hN
    split at hres
    · -- E3: `prinOfC = none` at `N·m₁`
      rename_i hnone
      obtain ⟨Bs', mcs', hsF', hm₁, D₁, hD₁, -⟩ := ratCore hC hA hd hr hrs R hel
      have hD : ⇑(scaleOf Δ • D₁) = Risch.GC.K.wdivFun inp.C s Δ := by
        funext Q
        rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, wdivFun_scale_divMults inp.C s Δ Q]
      have htor := tor_of_scale D₁ _ (scaleOf_pos Δ) (torsion_of_elementary_CQ hC hA hd hr hrs R hel _ hD)
      have h := prinOfC_mul_isSome (Algebra.IsAlgebraic.of_finite ℚ ℚ) _ _ _ _ hn hl hA
        (absIrrDecide_one_length inp.C hacc) s (Risch.GC.K.checkSupp_facts inp.C hcs) _ _ _ hbase _ hm₁
        ⟨D₁, hD₁, htor⟩ N N hN dvd_rfl _ le_rfl
      rw [hnone] at h
      cases h
    rename_i pc hpc
    split at hres
    · cases hres
    · -- E4
      rename_i hne
      have hN1 := (ordAtC_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hN).1
      obtain ⟨hk, he⟩ := ratBlock_ne hC hA hd hr hrs _ _ pc hpc R
      refine tail_notElem hC hA hd _ R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_)
        (ratTail1_residueFree hC hA hd hr hrs (by omega) _ hpc R) hne hel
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
    · cases hres
  · -- the `Kᵢ` log part
    have hB := checkMax_of_accept hA
    have hV := C4.hermC_V hB (gC inp B mc) hd
    have hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree :=
      hnl_of_resRat hn hl hB hV.2 hV.1 (by simpa using hr)
    unfold rbBranchC1 at hres
    dsimp only at hres
    rcases hp : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
    · rw [hp] at hres; cases hres
    rw [hp] at hres
    dsimp only at hres
    by_cases hno : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).any RBOut.isNoOrder
    · rw [ite_eq_left hno] at hres; cases hres
    rw [ite_eq_right hno] at hres
    by_cases hnp : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).any RBOut.isNotPrin
    · -- E5
      obtain ⟨o, ho, hoN⟩ := List.any_eq_true.1 hnp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      rw [rbAt1_ne_notPrin hC hacc hA hn hl hd i (List.mem_range.1 hi) R hel] at hoN
      cases hoN
    rw [ite_eq_right hnp] at hres
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    have hout : ∀ i, i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
        (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false ∧ (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false := fun i hi => by
      have hm : rbAtC1 inp B mc Bi mci δ hA hn hl hd i ∈ (List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
          (rbAtC1 inp B mc Bi mci δ hA hn hl hd) := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    split at hres
    · cases hres
    · -- E6
      rename_i hne
      have hcu_of : ∀ b ∈ logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map
            RBOut.mOf)
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map
            RBOut.NOf)
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map
            RBOut.gsOf)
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
      refine tail_notElem hC hA hd _ R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_)
        (rbTail1_residueFree hC hA hn hl hd hnl hp hout R) hne hel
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
    · cases hres

end Run

end Risch.GC.C6c.D5
