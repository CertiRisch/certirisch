import Risch.GC.C6c.SemSound4

/-!
# ADR 0065 C6c-6, S13 `integrateMC0_sound`

* `hnl_of_resRat`: with `resRatC = false` some residue factor is nonlinear (`resInfC_isSome`, §28.21: `R_∞` answers;
  a nonlinear irreducible factor `f` of `R_fin` or `R_∞` has a root `z` in `ℚ̄`, a root of `resPolyC`, hence of one of
  `resFactorsC`'s factors, which is `f` (both are `z`'s minimal polynomial)).
* `integrateMC0_sound` (S13): `integral` by C6c-2's S10; `notElementary` by E1 (`notElem_of_rf`, S3), E2 (`ratGate`),
  E3 (`ratPrin`), E4 (`tail_notElem`, S11), E5 (`rbAt_ne_notPrin`), E6 (`tail_notElem`, S12 with `hnl_of_resRat`);
  `refused` trivially.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

local instance instFactMonicSS5 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- **With `resRatC = false` some residue factor is nonlinear.** -/
theorem hnl_of_resRat {C : Curve} [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) {r : BElt}
    (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) (hVm : (tp r.d).Monic)
    (hrr : C4.resRatC C B mc r = false) :
    ∃ Ri ∈ C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree := by
  classical
  have hrd : r.d ≠ 0 := fun h0 => hVm.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  obtain ⟨p₀, hp₀⟩ := C4.resInfC_isSome hn hl hB hrd
  have hF0 : C4.resFinC C.n mc r ≠ 0 := fun h0 => (C4.resFinC_monic C.n mc r hR hVm).ne_zero
    (by rw [h0, CPolynomial.toPoly_zero])
  have hp0 : p₀ ≠ 0 := by
    obtain ⟨Bi, mci, hfin, hfac⟩ := C4.inf_setting hn hl
    have h := hp₀
    rw [C4.resInfC_eq B r hfin] at h
    obtain ⟨zs, hzs, rfl⟩ := Option.map_eq_some_iff.1 h
    intro h0
    have := C4.normPoly_monic zs (C4.entries_monic B r hfac hzs)
    rw [h0, CPolynomial.toPoly_zero] at this
    exact Polynomial.not_monic_zero this
  have hg0 : C4.resFinC C.n mc r * p₀ ≠ 0 := by
    intro h0
    have := congrArg CPolynomial.toPoly h0
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact hF0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
    · exact hp0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  -- a nonlinear factor of `R_fin` or `R_∞`, dividing `resPolyC`
  obtain ⟨f, hfirr, hfm, hf2, hfdvd⟩ : ∃ f : PQ, Irreducible (tp f) ∧ (tp f).Monic ∧ 2 ≤ f.natDegree ∧
      tp f ∣ tp (C4.resFinC C.n mc r * p₀) := by
    unfold C4.resRatC at hrr
    rw [hp₀] at hrr
    dsimp only at hrr
    rw [Bool.and_eq_false_iff] at hrr
    have key : ∀ q : PQ, q ≠ 0 → (factorQ q).all (fun fe => fe.1.natDegree == 1) = false →
        tp q ∣ tp (C4.resFinC C.n mc r * p₀) →
        ∃ f : PQ, Irreducible (tp f) ∧ (tp f).Monic ∧ 2 ≤ f.natDegree ∧ tp f ∣ tp (C4.resFinC C.n mc r * p₀) := by
      intro q hq hall hdq
      obtain ⟨fe, hfe, hne⟩ := List.all_eq_false.1 hall
      obtain ⟨hlc, hirr, -⟩ := (factorQ_spec q hq).2.2 fe hfe
      have hdeg := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
      refine ⟨fe.1, hirr, by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc], ?_,
        (C4.dvd_of_mem_factorQ hq hfe).trans hdq⟩
      rw [CPolynomial.natDegree_toPoly]
      have : fe.1.natDegree ≠ 1 := by simpa using hne
      rw [CPolynomial.natDegree_toPoly] at this
      omega
    rcases hrr with h | h
    · exact key _ hF0 h (by rw [CPolynomial.toPoly_mul]; exact dvd_mul_right _ _)
    · exact key _ hp0 h (by rw [CPolynomial.toPoly_mul]; exact dvd_mul_left _ _)
  -- a root in `ℚ̄`
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero Qb (tp f)
    (by rw [Polynomial.degree_eq_natDegree hfm.ne_zero, ← CPolynomial.natDegree_toPoly]; exact_mod_cast
      (show f.natDegree ≠ 0 by omega))
  have hzg : (tp (C4.resFinC C.n mc r * p₀)).eval₂ (algebraMap ℚ Qb) z = 0 := by
    obtain ⟨q, hq⟩ := hfdvd
    rw [hq, Polynomial.eval₂_mul, ← Polynomial.aeval_def, hz, zero_mul]
  obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZ_iff_factorQ hg0 z).1 ((mem_rootsZ hg0 z).2 hzg)
  obtain ⟨hlc, hirr, -⟩ := (factorQ_spec _ hg0).2.2 fe hfe
  have hfe0 : fe.1 ≠ 0 := ne_zero_of_lc hlc
  have hzfe' := (mem_rootsZ hfe0 z).1 hzfe
  have hmin1 := minpoly.eq_of_irreducible_of_monic hfirr hz hfm
  have hmin2 := minpoly.eq_of_irreducible_of_monic (x := z) hirr (by rw [Polynomial.aeval_def]; exact hzfe')
    (by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc])
  refine ⟨fe.1, ?_, ?_⟩
  · unfold C6a.resFactorsC C6a.resPolyC
    rw [hp₀]
    refine List.mem_map.2 ⟨fe, hfe, ?_⟩
    rw [hlc, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  · rw [CPolynomial.natDegree_toPoly, hmin2, ← hmin1, ← CPolynomial.natDegree_toPoly]
    exact hf2

/-- **C6c-6-S13 `integrateMC0_sound`** (`CompleteOn2.sound` for the partial run). Every answer of `integrateMC0`
holds in every realization: `integral` by S10; `notElementary` from
* C4b's inconsistency on the remainder (direct: S3, S6, S7 with C6c-1's S3; after the blocks: S11/S12, S6, S7);
* the degree gate (`degWK ≠ 0`; ℚ: S9, S8, `deg_divOf`; `Kᵢ`: S10, S8, `deg_divOf`);
* `prinOfC = none` (ℚ: S9, `deg_divOf`, CG-2 `principal_of_genus0`, S6 `prinOfC_complete` with S6b and S7/S8 of
  C6c-1+2; `Kᵢ`: S10, the same over `Kᵢ` through `checkAccept_map`);

`refused` trivially. -/
theorem integrateMC0_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC0 inp).Holds R := by
  classical
  rcases hres : integrateMC0 inp with a | _ | why
  · exact integrateMC0_holds inp Ck L R a hres
  swap
  · trivial
  show ¬ HasElementaryIntegralAnyConstants L R.gVal
  intro hel
  unfold integrateMC0 at hres
  by_cases hv : inp.C.Valid = false
  · rw [ite_eq_left hv] at hres; cases hres
  rw [ite_eq_right hv] at hres
  by_cases hd : inp.den = 0
  · rw [ite_eq_left hd] at hres; cases hres
  rw [ite_eq_right hd] at hres
  have hshape : 2 ≤ inp.C.n ∧ inp.C.low.length = inp.C.n := by
    have hv' : inp.C.Valid = true := by simpa using hv
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
    exact hv'
  split at hres
  swap
  · cases hres
  rename_i B mc Bi mci δ hacc
  by_cases hg0 : (AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0) = true
  swap
  · rw [ite_eq_right hg0] at hres; cases hres
  rw [ite_eq_left hg0] at hres
  have hA : AC.checkAccept inp.C B mc Bi mci δ = true := by
    simp only [Bool.and_eq_true] at hg0; exact hg0.1
  have hg : C5c.genusC δ = 0 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hg0; exact hg0.2
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have hC : CHyp inp.C := chyp_of_accept hA hshape.1 hshape.2
  split_ifs at hres with hz hr
  · -- E1: zero residues
    exact notElem_of_rf hC hA hd hres R (residueFree_of_resZeroC hC hA hd hz R) hel
  · -- all residues rational
    unfold ratBranchC0 at hres
    rcases hrs : C4.resDivC inp.C B mc (remC inp B mc) with _ | ⟨m, s, Δ⟩
    · rw [hrs] at hres; cases hres
    rw [hrs] at hres
    dsimp only at hres
    split_ifs at hres with hdeg
    · -- E2
      have h := ratGate hC hA hd hr hrs R hel
      simp [h] at hdeg
    have hdeg' : degWK s (divMults (scaleOf Δ) Δ) = 0 := by simpa using hdeg
    split at hres
    · -- E3
      rename_i hnone
      have h := ratPrin hC hacc hA hg hd hr hrs R hel
      rw [hnone] at h
      cases h
    rename_i pc hpc
    split at hres
    · cases hres
    · -- E4
      rename_i hne
      obtain ⟨hk, he⟩ := ratBlock_ne hC hA hd hr hrs _ _ pc hpc R
      refine tail_notElem hC hA hd _ R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_)
        (ratTail_residueFree hC hA hd hr hrs hdeg' hpc R) hne hel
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
      hnl_of_resRat hshape.1 hshape.2 hB hV.2 hV.1 (by simpa using hr)
    unfold rbBranchC0 at hres
    dsimp only at hres
    rcases hp : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
    · rw [hp] at hres; cases hres
    rw [hp] at hres
    dsimp only at hres
    by_cases hno : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC0 inp B mc Bi δ)).any RBOut.isNoOrder
    · rw [ite_eq_left hno] at hres; cases hres
    rw [ite_eq_right hno] at hres
    by_cases hnp : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC0 inp B mc Bi δ)).any RBOut.isNotPrin
    · -- E5
      obtain ⟨o, ho, hoN⟩ := List.any_eq_true.1 hnp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      rw [rbAt_ne_notPrin hC hacc hA hg hd i (List.mem_range.1 hi) R hel] at hoN
      cases hoN
    rw [ite_eq_right hnp] at hres
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    have hout : ∀ i, i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
        (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false := fun i hi => by
      have hm : rbAtC0 inp B mc Bi δ i ∈ (List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
          (rbAtC0 inp B mc Bi δ) := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    split at hres
    · cases hres
    · -- E6
      rename_i hne
      have hcu_of : ∀ b ∈ logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
            RBOut.mOf)
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
            RBOut.NOf)
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
            RBOut.gsOf)
          (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
            RBOut.usOf),
          ∃ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
            2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ∧
            b.1 = (C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∧
            ∀ cu ∈ b.2, ∃ k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree,
              cu.2 = (rbAtC0 inp B mc Bi δ i).usOf.getD k default := by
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
        (rbTail_residueFree hC hA hd hnl hp hout R) hne hel
      · obtain ⟨i, hi, h2, hb1, hcu'⟩ := hcu_of b hb
        obtain ⟨k, hk, hck⟩ := hcu' cu hcu
        rw [hb1] at hρ
        rw [hck]
        obtain ⟨h1, h2', -⟩ := rbAt_entry hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ
        exact ⟨h1, h2'⟩
      · obtain ⟨i, hi, h2, -, hcu'⟩ := hcu_of b hb
        obtain ⟨k, hk, hck⟩ := hcu' cu hcu
        rw [hck]
        obtain ⟨ρ, hρ⟩ := exists_mem_rootsZ (Ck := Ck) (le_trans (by norm_num) h2)
        exact (rbAt_entry hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ).2.2
    · cases hres

end Risch.GC.C6c
