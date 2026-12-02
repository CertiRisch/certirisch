import Risch.AlgC.M2.RB.RemTail
import Risch.AlgC.M2.RB.RBOut
import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.AlgC.M2.B3

/-!
# ADR 0058 part B, B5 (for M2-S1): the R-B path's `integral` answers

`rbBranch2_integral`: an `integral` answer of `rbBranch2 inp (red inp)` holds. It is the remainder tail
(`remTail_holds`) with `bs = logBlocks …`: each block's `μ` is a nonlinear `Rᵢ` (monic irreducible,
M2-S7c), and each log argument is a `prinOfK` certificate's function (`rbFactor_ok`, `rb_block_ne`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `resDivNFC` is `resDivNF` at unit witnesses. -/
lemma resDivNFC_eq_NF (F : FactorDeliverable) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField inp i).poly)] : resDivNFC F inp i = resDivNF F Unit inp i :=
  (resDivNFC_eq F inp i).trans (resDivNF_unit F inp i).symm

/-- `Kᵢ`'s modulus is `Rᵢ` (nonlinear, monic). -/
lemma resField_poly (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    (hm : (CPolynomial.toPoly ((resFactors inp).getD i 0)).Monic) :
    (resField inp i).poly = CPolynomial.toPoly ((resFactors inp).getD i 0) := by
  have hr : resField inp i = nfParams ((resFactors inp).getD i 0) h2 := by
    unfold resField; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]
  refine nfParams_poly _ h2 ?_
  rw [CPolynomial.leadingCoeff_toPoly]; exact hm

lemma resField_d (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree) :
    (resField inp i).d = ((resFactors inp).getD i 0).natDegree := by
  unfold resField; rw [dite_eq_left_of_eq_true (eq_true h2)]; rfl

/-- The base change of a `superM1` curve to `NF P` is irreducible. -/
lemma fact_bc (inp : AlgInput) (h : superM1 inp.C = true) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) := by
  obtain ⟨f, hf, hsq⟩ := squarefree_of_superM1 h
  have hgcd := b3_gcd h hf
  have hn := two_le_n_of_superF hf
  refine ⟨irreducible_baseChange_superF (NF P) inp.C f hf hsq (Nat.pos_of_ne_zero fun h0 => ?_)⟩
  rw [h0, Nat.gcd_zero_right] at hgcd; omega

/-- A block of `logBlocks` is a nonlinear factor with its entries. -/
lemma mem_logBlocks {inp : AlgInput} {cs : List (List PQ)} {ms Ns : List ℕ} {gs : List (List ℕ)}
    {us : List (List AElt)} {b : PQ × List (PQ × AElt)} (hb : b ∈ logBlocks inp cs ms Ns gs us) :
    ∃ i < (resFactors inp).length, 2 ≤ ((resFactors inp).getD i 0).natDegree ∧
      b = ((resFactors inp).getD i 0, logEntries ((resFactors inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i [])) := by
  unfold logBlocks at hb
  obtain ⟨i, hi, hb⟩ := List.mem_filterMap.1 hb
  split_ifs at hb with h2
  · exact ⟨i, List.mem_range.1 hi, h2, (Option.some_inj.1 hb).symm⟩

/-- `S₂` passes to `red inp`. -/
lemma S2_red {inp : AlgInput} (hS : S2 inp) : S2 (red inp) := ⟨hS.1, hS.2⟩

/-- **The R-B path's `integral` answers hold** (the R-B pieces read `J = red inp`, §11l). -/
theorem rbBranch2_integral (inp : AlgInput) (hS : S2 inp)
    (hR : isMonoZ (resPoly (upper (red (red inp)))) = false) (a : AlgAntider2)
    (h : rbBranch2 inp (red inp) = .integral a) (R : AlgReal inp Ck L) :
    (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  obtain ⟨-, hspec⟩ := resFactors_spec (red inp) hSJ.1 hSJ.2 hR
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
  simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
  refine remTail_holds hS.1 hS.2 _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) a h
  · obtain ⟨i, hi, -, rfl⟩ := mem_logBlocks hb
    obtain ⟨hm, hirr, -⟩ := hspec ((resFactors (red inp)).getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    exact ⟨hm, hirr⟩
  · obtain ⟨i, hi, h2, rfl⟩ := mem_logBlocks hb
    obtain ⟨hm, -, -, -⟩ := hspec ((resFactors (red inp)).getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    set outs := (List.range (resFactors (red inp)).length).map (rbAt (red inp) hSJ.1 f hf) with houts
    obtain ⟨k, hk, hcu2⟩ : ∃ k < ((resFactors (red inp)).getD i 0).natDegree,
        cu.2 = ((outs.map RBOut.usOf).getD i []).getD k default := by
      unfold logEntries at hcu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
      exact ⟨k, List.mem_range.1 hk, rfl⟩
    rw [hcu2]
    have hus : (outs.map RBOut.usOf).getD i [] = (rbAt (red inp) hSJ.1 f hf i).usOf := by
      rw [List.getD_eq_getElem _ _ (by simpa [outs] using hi)]; simp [outs]
    rw [hus]
    have hmem : rbAt (red inp) hSJ.1 f hf i ∈ outs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hno_i : (rbAt (red inp) hSJ.1 f hf i).isNoOrder = false := by simpa using hno _ hmem
    have hnp_i : (rbAt (red inp) hSJ.1 f hf i).isNotPrin = false := by simpa using hnp _ hmem
    unfold rbAt at hno_i hnp_i ⊢
    split_ifs with hc hlin
    · have := factResField (red inp) i hc.1 hc.2
      have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
      rw [dif_pos hc] at hno_i hnp_i
      cases hrb : rbFactor (red inp) i hSJ.1 f hf with
      | noOrder => rw [hrb] at hno_i; cases hno_i
      | notPrin => rw [hrb] at hnp_i; cases hnp_i
      | ok m N gs us =>
        obtain ⟨-, -, -, -, prec, hprec, hpcs⟩ := rbFactor_ok (red inp) i hSJ.1 f hf hrb
        rw [resDivNFC_eq_NF] at hprec hpcs
        obtain ⟨-, -, -, -, -, -, hlenD, -⟩ := resDivNF_spec F2 (red inp) hSJ hlenJ i hi h2
          (F2 (resField (red inp) i)).toIrrCert
        have hkD : k < (resDivNF F2 Unit (red inp) i).2.2.length := by rw [hlenD]; exact hk
        have hne : (resDivNF F2 Unit (red inp) i).2.2 ≠ [] := by
          intro h0; rw [h0] at hkD; exact Nat.not_lt_zero _ hkD
        obtain ⟨pc, hpc, hu⟩ := hpcs k hkD
        simp only [RBOut.usOf]
        rw [hu]
        have hρ' : aeval ρ (resField (red inp) i).poly = 0 := by
          rw [resField_poly (red inp) i h2 hm, aeval_def]
          exact cval_of_mem_rootsZ (fun h0 => by
            rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
        exact rb_block_ne F2 (red inp) hSJ hlenJ i hi h2 _ prec (hprec hne) pc hpc R.toRed ρ hρ'
    · exact absurd h2 (by omega)
    · rw [dif_neg hc, if_neg hlin] at hno_i; cases hno_i

end Risch.AlgC.M2
