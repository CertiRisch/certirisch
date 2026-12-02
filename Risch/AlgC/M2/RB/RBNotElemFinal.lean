import Risch.AlgC.M2.RB.RBNotElemA
import Risch.AlgC.M2.RB.RemTailNE
import Risch.AlgC.M2.RB.LogBlocks

/-!
# ADR 0058 part B, B5 (for M2-S1): the R-B path's `notElementary` answers

`rbBranch2_notElem`: an R-B `notElementary` comes from a `notPrin` factor (`rb_notPrin_base`,
`rb_notPrin_A`) or from `solveRest2` on the remainder, which is residue-free: the log blocks carry
`g − g₀`'s residues (M2-S17, its `hu` by `rb_hu_core`), M2-S18 gives the remainder's value, and `v₀′` is a
derivative (`remTail_notElem`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- In the final branch, a nonlinear factor's run is an `ok` of `rbFactor`. -/
lemma rb_final_ok (J : AlgInput) (h : superM1 J.C = true) (f : PQ) (hf : superF J.C = some f) (i : ℕ)
    (hno : (rbAt J h f hf i).isNoOrder = false) (hnp : (rbAt J h f hf i).isNotPrin = false)
    (h2 : 2 ≤ ((resFactors J).getD i 0).natDegree) :
    ∃ (hc : 2 ≤ ((resFactors J).getD i 0).natDegree ∧
        checkIrrZ ((resFactors J).getD i 0) (zcertOf ((resFactors J).getD i 0)) = true)
      (m N : ℕ) (gs : List ℕ) (us : List AElt),
      @rbFactor J i (factResField J i hc.1 hc.2) h f hf = .ok m N gs us ∧
      rbAt J h f hf i = .ok m N gs us := by
  unfold rbAt at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · refine ⟨hc, ?_⟩
    cases hrb : @rbFactor J i (factResField J i hc.1 hc.2) h f hf with
    | noOrder => rw [hrb] at hno; cases hno
    | notPrin => rw [hrb] at hnp; cases hnp
    | ok m N gs us => exact ⟨m, N, gs, us, rfl, rfl⟩
  · exact absurd h2 (by omega)
  · cases hno

/-- Every run's `m` and `N` are nonzero. -/
lemma rbAt_mN (J : AlgInput) (hS : S2 J) (hlen : J.num.length ≤ J.C.n) (h : superM1 J.C = true)
    (f : PQ) (hf : superF J.C = some f) (i : ℕ) (hi : i < (resFactors J).length) :
    (rbAt J h f hf i).mOf ≠ 0 ∧ (rbAt J h f hf i).NOf ≠ 0 := by
  unfold rbAt
  split_ifs with hc hlin
  · have := factResField J i hc.1 hc.2
    cases hrb : rbFactor J i h f hf with
    | noOrder => exact ⟨one_ne_zero, one_ne_zero⟩
    | notPrin => exact ⟨one_ne_zero, one_ne_zero⟩
    | ok m N gs us =>
      obtain ⟨hm, hN, -⟩ := rbFactor_ok J i h f hf hrb
      have := fact_bc J h (resField J i)
      obtain ⟨-, -, -, -, hm1, -⟩ := resDivNF_spec F2 J hS hlen i hi hc.1 (F2 (resField J i)).toIrrCert
      rw [resDivNFC_eq_NF] at hm
      exact ⟨by simp only [RBOut.mOf]; omega, by simp only [RBOut.NOf]; omega⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩

/-- One coordinate of a nonlinear factor, in the final branch: its certificate and log argument. -/
lemma rb_entry (J : AlgInput) (hSJ : S2 J) (hlenJ : J.num.length ≤ J.C.n) (f : PQ)
    (hf : superF J.C = some f) (i : ℕ) (hi : i < (resFactors J).length)
    (h2 : 2 ≤ ((resFactors J).getD i 0).natDegree) [Fact (Irreducible (resField J i).poly)]
    (hno : (rbAt J hSJ.1 f hf i).isNoOrder = false) (hnp : (rbAt J hSJ.1 f hf i).isNotPrin = false)
    (k : ℕ) (hk : k < ((resFactors J).getD i 0).natDegree) :
    ∃ (N prec : ℕ) (pc : PCert (NF (resField J i))), 2 ≤ prec ∧
      prinOfK (J.C.baseChange (NF (resField J i)))
        (supportNK F2 (resField J i) (J.C.baseChange (NF (resField J i))) (resDivNF F2 Unit J i).2.1 prec)
        (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit J i).2.2.getD k default))
          ((resDivNF F2 Unit J i).2.2.getD k default))) = some pc ∧
      (rbAt J hSJ.1 f hf i).usOf.getD k default = aeltOfK pc.u (piPow ((supportNK F2 (resField J i)
        (J.C.baseChange (NF (resField J i))) (resDivNF F2 Unit J i).2.1 prec).fins.map (·.π)) pc.aexp) ∧
      (rbAt J hSJ.1 f hf i).gsOf.getD k 1 = scaleOf ((resDivNF F2 Unit J i).2.2.getD k default) ∧
      (rbAt J hSJ.1 f hf i).mOf = (resDivNF F2 Unit J i).1 ∧ (rbAt J hSJ.1 f hf i).NOf = N := by
  obtain ⟨hc, m, N, gs, us, hrb, hat⟩ := rb_final_ok J hSJ.1 f hf i hno hnp h2
  have hrb' : rbFactor J i hSJ.1 f hf = .ok m N gs us := hrb
  obtain ⟨hm, -, hgs, hlenus, prec, hprec, hpcs⟩ := rbFactor_ok J i hSJ.1 f hf hrb'
  rw [resDivNFC_eq_NF] at hm hgs hlenus hprec hpcs
  have := fact_bc J hSJ.1 (resField J i)
  obtain ⟨-, -, -, -, -, -, hlenD, -⟩ := resDivNF_spec F2 J hSJ hlenJ i hi h2 (F2 (resField J i)).toIrrCert
  have hkD : k < (resDivNF F2 Unit J i).2.2.length := by rw [hlenD]; exact hk
  have hne : (resDivNF F2 Unit J i).2.2 ≠ [] := by
    intro h0; rw [h0] at hkD; exact Nat.not_lt_zero _ hkD
  obtain ⟨pc, hpc, hu⟩ := hpcs k hkD
  refine ⟨N, prec, pc, hprec hne, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hat]; exact hu
  · rw [hat]; simp only [RBOut.gsOf, hgs]
    rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map,
      List.getD_eq_getElem _ _ hkD]
  · rw [hat]; simp only [RBOut.mOf, hm]
  · rw [hat]; rfl

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

set_option maxHeartbeats 1600000 in
/-- **The R-B path's `notElementary` answers hold.** -/
theorem rbBranch2_notElem (inp : AlgInput) (hS : S2 inp)
    (hR : isMonoZ (resPoly (upper (red (red inp)))) = false)
    (hnl : ∃ Ri ∈ resFactors (red inp), 2 ≤ Ri.natDegree)
    (h : rbBranch2 inp (red inp) = .notElementary) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  obtain ⟨hnd, hspec⟩ := resFactors_spec (red inp) hSJ.1 hSJ.2 hR
  have hmem_i : ∀ i, i < (resFactors (red inp)).length →
      (resFactors (red inp)).getD i 0 ∈ resFactors (red inp) := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  unfold rbBranch2 at h
  rw [dif_pos hSJ.1] at h
  split at h
  · cases h
  rename_i f hf
  split at h
  · cases h
  rename_i cs hcs
  dsimp only at h
  split_ifs at h with hno hnp
  · -- a `notPrin` factor
    obtain ⟨o, ho, hop⟩ := List.any_eq_true.1 hnp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hi
    unfold rbAt at hop
    split_ifs at hop with hc hlin
    · have := factResField (red inp) i hc.1 hc.2
      cases hrb : rbFactor (red inp) i hSJ.1 f hf with
      | ok m N gs us => rw [hrb] at hop; cases hop
      | noOrder => rw [hrb] at hop; cases hop
      | notPrin =>
        cases hA : basePt (red inp).C with
        | some xy => exact rb_notPrin_base inp hS i hi hc.1 f hf xy.1 xy.2 hA hrb R
        | none => exact rb_notPrin_A inp hS i hi hc.1 f hf hA hrb R
    · cases hop
    · cases hop
  · -- the remainder
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    set outs := (List.range (resFactors (red inp)).length).map (rbAt (red inp) hSJ.1 f hf) with houts
    have hout : ∀ i, i < (resFactors (red inp)).length →
        (rbAt (red inp) hSJ.1 f hf i).isNoOrder = false ∧ (rbAt (red inp) hSJ.1 f hf i).isNotPrin = false :=
      fun i hi => by
        have hm : rbAt (red inp) hSJ.1 f hf i ∈ outs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
        exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    have hget : ∀ {β : Type} (g : RBOut → β) (d : β) (i : ℕ), i < (resFactors (red inp)).length →
        (outs.map g).getD i d = g (rbAt (red inp) hSJ.1 f hf i) := fun g d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa [outs] using hi)]; simp [outs]
    -- the block conditions, for every realization of `J`
    have hblk : ∀ {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R₁ : AlgReal (red inp) Ck L),
        ∀ b ∈ logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
          (outs.map RBOut.usOf), ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
          R₁.kx ρ cu.2.den ≠ 0 ∧ R₁.eval ρ cu.2 ≠ 0 := by
      intro Ck L _ _ _ _ _ _ _ R₁ b hb ρ hρ cu hcu
      obtain ⟨i, hi, h2, rfl⟩ := mem_logBlocks hb
      obtain ⟨hm, -, -, -⟩ := hspec _ (hmem_i i hi)
      obtain ⟨k, hk, hcu2⟩ : ∃ k < ((resFactors (red inp)).getD i 0).natDegree,
          cu.2 = ((outs.map RBOut.usOf).getD i []).getD k default := by
        unfold logEntries at hcu
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
        exact ⟨k, List.mem_range.1 hk, rfl⟩
      rw [hcu2, hget _ _ i hi]
      have hc : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree ∧
          checkIrrZ ((resFactors (red inp)).getD i 0) (zcertOf ((resFactors (red inp)).getD i 0)) = true := by
        obtain ⟨hc, -⟩ := rb_final_ok (red inp) hSJ.1 f hf i (hout i hi).1 (hout i hi).2 h2; exact hc
      have := factResField (red inp) i hc.1 hc.2
      obtain ⟨N, prec, pc, hprec, hpc, hu, -, -, -⟩ :=
        rb_entry (red inp) hSJ hlenJ f hf i hi h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hu]
      have hρ' : aeval ρ (resField (red inp) i).poly = 0 := by
        rw [resField_poly (red inp) i h2 hm, aeval_def]
        exact cval_of_mem_rootsZ (fun h0 => by
          rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
      have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
      exact rb_block_ne F2 (red inp) hSJ hlenJ i hi h2 _ prec hprec pc hpc R₁ ρ hρ'
    refine remTail_notElem hS.1 hS.2 _ R (hblk R.toRed) ?_ h
    -- the remainder is residue-free: M2-S17 and M2-S18
    intro Ck' L' _ _ _ _ _ _ _ R₀ p
    let R₁ : AlgReal (red inp) Ck' L' := R₀.ofRem
    have hed := remBlocks_d_ne hSJ.1 hSJ.2 (logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)) R₁ (hblk R₁)
    have e1 : R₀.gVal = (R₁.toRem (bReduce (remBlocks (red inp) (logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf))))).gVal := rfl
    rw [e1, gVal_remIn_bReduce hSJ.1 R₁ _ hed, gVal_remBlocks hSJ.1 hSJ.2 hlenJ (logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)) R₁ (hblk R₁)]
    have e2 : R₁.gVal - ((logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)).map (blockVal R₁)).sum - (g0Val R₁ - (R₁.eval 0 (ratV2 (red inp)))′) =
        (R₁.gVal - g0Val R₁ - ((logBlocks (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)).map (blockVal R₁)).sum) + (R₁.eval 0 (ratV2 (red inp)))′ := by ring
    rw [e2, DPlace.res_add, DPlace.res_deriv, add_zero]
    -- M2-S17
    obtain ⟨cs', hcs', hchk⟩ := psiOf_spec F2 (resFactors (red inp)) hnd
      (fun Ri hRi => ⟨(hspec Ri hRi).1, (hspec Ri hRi).2.1⟩)
    rw [hcs] at hcs'
    obtain rfl := Option.some.inj hcs'
    refine logBlocks_res F2 (red inp) hSJ hlenJ cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) ?_ R₁ p
    · by_cases hi : i < (resFactors (red inp)).length
      · rw [hget _ _ i hi]; exact (rbAt_mN (red inp) hSJ hlenJ hSJ.1 f hf i hi).1
      · rw [List.getD_eq_default _ _ (by simpa [outs] using hi)]; exact one_ne_zero
    · by_cases hi : i < (resFactors (red inp)).length
      · rw [hget _ _ i hi]; exact (rbAt_mN (red inp) hSJ hlenJ hSJ.1 f hf i hi).2
      · rw [List.getD_eq_default _ _ (by simpa [outs] using hi)]; exact one_ne_zero
    · intro Ck L _ _ _ _ _ _ _ R₂ i hi h2 k hk ρ hρ q
      obtain ⟨hm, -, -, -⟩ := hspec _ (hmem_i i hi)
      have hc : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree ∧
          checkIrrZ ((resFactors (red inp)).getD i 0) (zcertOf ((resFactors (red inp)).getD i 0)) = true := by
        obtain ⟨hc, -⟩ := rb_final_ok (red inp) hSJ.1 f hf i (hout i hi).1 (hout i hi).2 h2; exact hc
      have := factResField (red inp) i hc.1 hc.2
      have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
      obtain ⟨N, prec, pc, hprec, hpc, hu, hgs, hmm, hNN⟩ :=
        rb_entry (red inp) hSJ hlenJ f hf i hi h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hu, hgs, hmm, hNN]
      have hρ' : aeval ρ (resField (red inp) i).poly = 0 := by
        rw [resField_poly (red inp) i h2 hm, aeval_def]
        exact cval_of_mem_rootsZ (fun h0 => by
          rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
      have := rb_hu_core F2 (red inp) hSJ hlenJ i hi h2 k hk N prec hprec pc hpc R₂ ρ hρ' q
      rwa [resField_d (red inp) i h2] at this

end Risch.AlgC.M2
