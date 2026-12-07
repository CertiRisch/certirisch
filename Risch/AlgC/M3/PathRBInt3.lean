import Risch.AlgC.M3.PathRBTot3

/-!
# ADR 0060 S6b: the R-B path's `integral` answers (milestone 2's `RBIntegral` on K1)

`rbBranch3_integral`: an `integral` answer of `rbBranch3 inp (red inp)` holds. It is the remainder tail
(`remTail_holds3`) with `bs = logBlocks3 …`: each block's `μ` is a nonlinear factor of the joined list (monic
irreducible, `resFactors_spec3`), and each log argument is a `prinOfK3` certificate's function (`rbFactor3_ok`,
`rb_block_ne3`).
-/

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- `Kᵢ`'s modulus is `Rᵢ` (nonlinear, monic). -/
lemma resField3_poly (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree)
    (hm : (CPolynomial.toPoly ((resFactors3 inp).getD i 0)).Monic) :
    (resField3 inp i).poly = CPolynomial.toPoly ((resFactors3 inp).getD i 0) := by
  have hr : resField3 inp i = nfParams ((resFactors3 inp).getD i 0) h2 := by
    unfold resField3; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]
  refine nfParams_poly _ h2 ?_
  rw [CPolynomial.leadingCoeff_toPoly]; exact hm


lemma mem_logBlocks3 {inp : AlgInput} {cs : List (List PQ)} {ms Ns : List ℕ} {gs : List (List ℕ)}
    {us : List (List AElt)} {b : PQ × List (PQ × AElt)} (hb : b ∈ logBlocks3 inp cs ms Ns gs us) :
    ∃ i < (resFactors3 inp).length, 2 ≤ ((resFactors3 inp).getD i 0).natDegree ∧
      b = ((resFactors3 inp).getD i 0, logEntries ((resFactors3 inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i [])) := by
  unfold logBlocks3 at hb
  obtain ⟨i, hi, hb⟩ := List.mem_filterMap.1 hb
  split_ifs at hb with h2
  · exact ⟨i, List.mem_range.1 hi, h2, (Option.some_inj.1 hb).symm⟩


/-- **The block conditions** for one coordinate's log argument: its denominator is nonzero at `x`, and
it is a nonzero function (B3's certificate function is nonzero). -/
theorem rb_block_ne3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors3 inp).length)
    (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]
    (m₀ : Mults) (prec : ℕ) (hprec : 2 ≤ prec) (pc : PCert (NF (resField3 inp i)))
    (hpc : prinOfK3 (inp.C.baseChange (NF (resField3 inp i)))
      (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i)))
        (resDivNF3 F Unit inp i).2.1 prec) m₀ = some pc)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resField3 inp i).poly = 0) :
    R.kx ρ (aeltOfK pc.u (piPow ((supportNK3 F (resField3 inp i)
        (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec).fins.map (·.π))
        pc.aexp)).den ≠ 0 ∧
    R.eval ρ (aeltOfK pc.u (piPow ((supportNK3 F (resField3 inp i)
        (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec).fins.map (·.π))
        pc.aexp)) ≠ 0 := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  obtain ⟨⟨B, mc, Bi, mci, hsf⟩, -, -⟩ := wdivFunK_fibreOfNK3 F inp hS hlen i hi h2
    (F (resField3 inp i)).toIrrCert prec hprec m₀
  have hc := PowCtx3.of_bc (K := NF (resField3 inp i)) inp.C hS.1
  have hchk := prinOfK3_check _ _ m₀ pc hpc
  obtain ⟨-, -, -, -, ha0, -⟩ := Risch.GC.K.prin_sound_mixed _ B mc Bi mci _ m₀ (zeroOnK _) pc
    hsf (powBK (inp.C.baseChange (NF (resField3 inp i))).n) (mcPowK _) hc.hmax hchk
  have hlenu : pc.u.length = inp.C.n := by
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.1.1.1.1.1.1.2
  unfold Risch.GC.K.aElem at ha0
  refine ⟨?_, ?_⟩
  · show R.kx ρ (nfRow _) ≠ 0
    rw [kx_nfRow _ ρ hρ]
    refine eval₂_x_ne_zero _ R _ fun h0 => ha0 ?_
    rw [h0, map_zero, div_zero]
  · rw [eval_aeltOfK _ ρ hρ R pc.u _ hlenu]
    exact (map_ne_zero_iff _ (embRK (NF (resField3 inp i)) R (embAt (resField3 inp i) ρ hρ)).injective).2 ha0


/-- `S2K` passes to `red inp`. -/
lemma S2K_red {inp : AlgInput} (hS : S2K inp) : S2K (red inp) := ⟨hS.1, hS.2⟩

/-- **The R-B path's `integral` answers hold** (the R-B pieces read `J = red inp`). -/
theorem rbBranch3_integral (inp : AlgInput) (hS : S2K inp)
    (hR : isMonoZ (resPoly3 (red inp)) = false) (a : AlgAntider2)
    (h : rbBranch3 inp (red inp) = .integral a) (R : AlgReal inp Ck L) :
    (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  classical
  have hSJ := S2K_red hS
  have hlenJ := length_red inp
  obtain ⟨-, hspec⟩ := resFactors_spec3 (red inp) hSJ.1 hSJ.2 hR
  unfold rbBranch3 at h
  rw [dif_pos hSJ.1] at h
  split at h
  · cases h
  rename_i f hf
  split at h
  · cases h
  rename_i cs hcs
  dsimp only at h
  split_ifs at h with hno hnp
  simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
  refine remTail_holds3 hS.1 hS.2 _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) a h
  · obtain ⟨i, hi, -, rfl⟩ := mem_logBlocks3 hb
    obtain ⟨hm, hirr, -⟩ := hspec ((resFactors3 (red inp)).getD i 0)
      (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    exact ⟨hm, hirr⟩
  · obtain ⟨i, hi, h2, rfl⟩ := mem_logBlocks3 hb
    obtain ⟨hm, -, -, -⟩ := hspec ((resFactors3 (red inp)).getD i 0)
      (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    set outs := (List.range (resFactors3 (red inp)).length).map (rbAt3 (red inp) hSJ.1 f hf) with houts
    obtain ⟨k, hk, hcu2⟩ : ∃ k < ((resFactors3 (red inp)).getD i 0).natDegree,
        cu.2 = ((outs.map RBOut.usOf).getD i []).getD k default := by
      unfold logEntries at hcu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
      exact ⟨k, List.mem_range.1 hk, rfl⟩
    rw [hcu2]
    have hus : (outs.map RBOut.usOf).getD i [] = (rbAt3 (red inp) hSJ.1 f hf i).usOf := by
      rw [List.getD_eq_getElem _ _ (by simpa [outs] using hi)]; simp [outs]
    rw [hus]
    have hmem : rbAt3 (red inp) hSJ.1 f hf i ∈ outs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hno_i : (rbAt3 (red inp) hSJ.1 f hf i).isNoOrder = false := by simpa using hno _ hmem
    have hnp_i : (rbAt3 (red inp) hSJ.1 f hf i).isNotPrin = false := by simpa using hnp _ hmem
    unfold rbAt3 at hno_i hnp_i ⊢
    split_ifs with hc hlin
    · have := factResField3 (red inp) i hc.1 hc.2
      have := fact_bc3 (red inp).C hSJ.1 (resField3 (red inp) i)
      rw [dif_pos hc] at hno_i hnp_i
      cases hrb : rbFactor3 (red inp) i hSJ.1 f hf (lenInf3_resDivNFU3 F2 (red inp) i hSJ.1 hf) with
      | noOrder => rw [hrb] at hno_i; cases hno_i
      | notPrin => rw [hrb] at hnp_i; cases hnp_i
      | ok m N gs us =>
        obtain ⟨-, -, -, -, prec, hprec, hpcs⟩ := rbFactor3_ok (red inp) i hSJ.1 f hf _ hrb
        rw [resDivNFC3_eq, ← resDivNF3_unit] at hprec hpcs
        obtain ⟨-, -, -, -, -, -, hlenD, -⟩ := resDivNF_spec3 F2 (red inp) hSJ hlenJ i hi h2
          (F2 (resField3 (red inp) i)).toIrrCert
        have hkD : k < (resDivNF3 F2 Unit (red inp) i).2.2.length := by rw [hlenD]; exact hk
        have hne : (resDivNF3 F2 Unit (red inp) i).2.2 ≠ [] := by
          intro h0; rw [h0] at hkD; exact Nat.not_lt_zero _ hkD
        obtain ⟨pc, hpc, hu⟩ := hpcs k hkD
        simp only [RBOut.usOf]
        rw [hu]
        have hρ' : aeval ρ (resField3 (red inp) i).poly = 0 := by
          rw [resField3_poly (red inp) i h2 hm, aeval_def]
          exact cval_of_mem_rootsZ (fun h0 => by
            rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
        exact rb_block_ne3 F2 (red inp) hSJ hlenJ i hi h2 _ prec (hprec hne) pc hpc R.toRed ρ hρ'
    · exact absurd h2 (by omega)
    · rw [dif_neg hc, if_neg hlin] at hno_i; cases hno_i

end Risch.AlgC.M3
