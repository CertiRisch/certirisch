import Risch.GC.C6c5.SoundTail

/-!
# ADR 0065 C6c-5 (part 3): toward S2, the `Kᵢ` branch with general `N`

* `rbAtC1_NOf_ne`, `rbAtC1_mOf_ne`, `rbAt1_hu` (C6c-6's `rbAtC0_*`, `rbAt_hu` through `rbFactorC1_ok`, `hu_coreC1`);
* `rbTail1_residueFree` (C6c-6's S12 for `rbBranchC1`);
* `rbAt1_ne_notPrin`: under an elementary integral no factor is `notPrin` (the degree gate as at genus 0, `rbCoreK`;
  the torsion exit by `prinOfC_mul_isSome`, with `torsion_of_elementary_CK`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

local instance instFactMonicD5R (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section RB

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `NOf` of `rbAtC1` is never `0`. -/
lemma rbAtC1_NOf_ne {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) : (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).NOf ≠ 0 := by
  unfold rbAtC1
  dsimp only
  split_ifs with hi hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1 = o
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨-, -, -, hN, -⟩ := rbFactorC1_ok hA hn hl hd i hi hc.1 ho
      exact hN
    · simp [RBOut.NOf]
    · simp [RBOut.NOf]
  all_goals simp [RBOut.NOf]

/-- `mOf` of `rbAtC1` is never `0`. -/
lemma rbAtC1_mOf_ne [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).mOf ≠ 0 := by
  unfold rbAtC1
  dsimp only
  rw [dite_eq_left hi]
  split_ifs with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hB := checkMax_of_accept hA
    have hV := C4.hermC_V hB (gC inp B mc) hd
    obtain ⟨m', s0, mDs', Bi', mci', hsome, -, hm1, -⟩ :=
      C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi hc.1
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1 = o
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -⟩ := rbFactorC1_ok hA hn hl hd i hi hc.1 ho
      rw [hsome] at hr
      cases hr
      simp only [RBOut.mOf]
      omega
    · simp [RBOut.mOf]
    · simp [RBOut.mOf]
  all_goals simp [RBOut.mOf]

/-- **`rbAt_hu` for `rbAtC1`**: each coordinate's log argument has order `(mOf·NOf/gₖ)·coord_k(avg res g)`. -/
theorem rbAt1_hu [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false)
    (hnp : (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false)
    (k : ℕ) (hk : k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))
    (p : DPlace Ck L) :
    (((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).gsOf.getD k 1 : ℕ) : ℚ) *
        ((p.φ (R.eval ρ ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).usOf.getD k default))).order : ℚ) =
      ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).mOf : ℚ) * ((rbAtC1 inp B mc Bi mci δ hA hn hl hd i).NOf : ℚ) *
        coordAt ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ (avgOver ρ (p.res R.gVal)) k := by
  unfold rbAtC1 at hno hnp ⊢
  dsimp only at hno hnp ⊢
  rw [dite_eq_left hi] at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hρ' := aeval_resFieldC hi h2 hρ
    rw [← resFieldC_d inp.C B mc (remC inp B mc) i h2]
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1 = o at hno hnp ⊢
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -, rfl, -, Nl, hpc⟩ := rbFactorC1_ok hA hn hl hd i hi hc.1 ho
      obtain ⟨hlenD, -⟩ := suppFacts_resDivCK hC hA hd i hi h2 hr 0
      have hkD : k < mDs.length := by rw [hlenD]; exact hk
      obtain ⟨pc, hpc, hu⟩ := hpc k hkD
      simp only [RBOut.usOf, RBOut.gsOf, RBOut.mOf, RBOut.NOf]
      rw [hu, List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map,
        ← List.getD_eq_getElem _ default hkD]
      exact hu_coreC1 hC hA hd i hi h2 hr k hkD Nl N _ _ pc hpc R ρ hρ' p
    · simp [RBOut.isNoOrder] at hno
    · simp [RBOut.isNotPrin] at hnp
  · exact absurd h2 (by omega)
  · simp [RBOut.isNoOrder] at hno

/-- **`rbTail_residueFree` for `rbBranchC1`**: in the final branch `g` minus the log blocks is residue-free. -/
theorem rbTail1_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) {cs : List (List PQ)}
    (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false ∧ (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.mOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.NOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map RBOut.gsOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map
        RBOut.usOf)).map (blockVal R)).sum) = 0 := by
  classical
  obtain ⟨hnd, hmi⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs', hcs', hchk⟩ := psiOf_spec C4.F _ hnd hmi
  rw [hcs] at hcs'
  cases hcs'
  have hget : ∀ {β : Type} (f : RBOut → β) (d : β) (i : ℕ),
      i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map f).getD i d
        = f (rbAtC1 inp B mc Bi mci δ hA hn hl hd i) := fun f d i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map, List.getElem_range]
  have hout' : ∀ {β : Type} (f : RBOut → β) (d : β) (i : ℕ),
      ¬ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)).map f).getD i d
        = d := fun f d i hi => by
    rw [List.getD_eq_default _ _ (by simp; omega)]
  refine logBlocks_resC C4.F _ hmi cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) R p
    (fun i hi h2 k hk ρ hρ => ?_) (res_span_C hC hA hd hnl R p)
  · by_cases hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC1_mOf_ne hC hA hn hl hd i hi
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · by_cases hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC1_NOf_ne hA hn hl hd i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi]
    exact rbAt1_hu hC hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ p

/-- **Under an elementary integral no factor of `rbBranchC1` is `notPrin`** (E5 with `N`). -/
theorem rbAt1_ne_notPrin [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNotPrin = false := by
  unfold rbAtC1
  dsimp only
  rw [dite_eq_left hi]
  split_ifs with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hAK := checkAccept_bc (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) hA
    have hB := checkMax_of_accept hA
    have hV := C4.hermC_V hB (gC inp B mc) hd
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1 = o
    rcases o with _ | _ | _
    · rfl
    · rfl
    exfalso
    unfold rbFactorC1 at ho
    dsimp only at ho
    split at ho
    · cases ho
    rename_i m0 s mDs hr
    obtain ⟨m', s0, mDs', Bi'', mci'', hsome, -, -, hsF0, -, hcm, -⟩ :=
      C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi hc.1
    have hsome' := hsome
    rw [hr] at hsome
    cases hsome
    split at ho
    · rename_i hds
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 hds
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
      have hkd : mDs[k] = mDs.getD k default := (List.getD_eq_getElem _ _ hk).symm
      obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg0⟩ := rbCoreK hC hA hd i hi hc.1 hr k hk R hel
      rw [deg_wdiv_eq_degWK _ _ s hsF _ hm₁ D₁ hD₁, ← hkd] at hdeg0
      simp [hdeg0] at hne
    rename_i hds
    split at ho
    · cases ho
    rename_i Bs mcs hf
    split at ho
    swap
    · cases ho
    rename_i hfl
    have := (C6a.checkFlat_sound _ _ hfl).1
    have : Fact (Irreducible (CM.mapC (Srch.embOf _ _ hfl)
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))).toPolyK) :=
      ⟨irr_mapC_bc_of_accept _ _ hA⟩
    split at ho
    swap
    · cases ho
    rename_i hbase
    split at ho
    swap
    · cases ho
    rename_i hall
    split at ho
    · cases ho
    rename_i hus
    apply hus
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
    have hkd : mDs[k] = mDs.getD k default := (List.getD_eq_getElem _ _ hk).symm
    obtain ⟨Nk, hNk⟩ := Option.isSome_iff_exists.1
      (List.all_eq_true.1 hall _ (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hk))))
    dsimp only at hNk
    rw [Option.isSome_map]
    have hsF := suppFacts_runK hA hn hl hd i hi hc.1 hr hf
    have hm₁ := checkMults_divMults s _ (scaleOf (mDs.getD k default)) (hcm k hk)
    rw [← hkd] at hm₁
    obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hm₁
    have hD : ⇑(scaleOf (mDs.getD k default) • D₁) = Risch.GC.K.wdivFun
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s (mDs.getD k default) := by
      funext Q
      rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, hkd]
      conv_rhs => rw [← scaleM_divMults (mDs.getD k default)]
      exact (Risch.GC.K.wdivFun_scaleM _ _ _ _ Q).symm
    have htor := tor_of_scale D₁ _ (scaleOf_pos _)
      (torsion_of_elementary_CK hC hA hd i hi hc.1 hsome' k hk R hel _ hD)
    have hone : (MaxCert.bc (K := NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) mc).one.length ≤
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).n := by
      have := absIrrDecide_one_length inp.C hacc
      simp only [MaxCert.bc, List.length_map]
      exact this
    have hlK : (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).low.length =
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).n := by
      simp [Curve.baseChange, hl]
    refine prinOfC_mul_isSome NF.isAlgebraic _ _ _ _ hn hlK (checkAccept_runK _ hA) hone s hsF _ _ _ hbase _ hm₁
      ⟨D₁, hD₁, htor⟩ Nk _ hNk (dvd_foldl_lcm _ _ _ (Or.inl (List.mem_map.2 ⟨_, List.mem_map_of_mem
        (List.mem_map_of_mem (List.getElem_mem hk)), by rw [hNk]; rfl⟩))) _ ?_
    apply le_foldl_max_of_mem
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨mDs[k], List.getElem_mem hk, rfl⟩, rfl⟩
  · rfl
  · rfl

end RB

end Risch.GC.C6c.D5
