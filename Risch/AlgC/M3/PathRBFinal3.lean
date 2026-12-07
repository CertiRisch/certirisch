import Risch.AlgC.M3.PathRBNEA3
import Risch.AlgC.M2.RB.RBNotElemFinal
import Risch.AlgC.M3.LogBlocks3

/-!
# ADR 0060 S6b: the R-B path's `notElementary` answers (milestone 2's `RBNotElemFinal` on K1)

`rbBranch3_notElem`: an R-B `notElementary` comes from a `notPrin` factor (`rb_notPrin_base3`, `rb_notPrin_A3`) or
from `solveRest3` on the remainder, which is residue-free: the log blocks carry `g − g₀`'s residues
(`logBlocks_res3`, its `hu` by `rb_hu_core3`), `gVal_remBlocks3` gives the remainder's value, and `v₀′` is a
derivative (`remTail_notElem3`). Like milestone 2's, it assumes a factor of degree `≥ 2` (`hnl`).
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.AlgC.M2 Polynomial Risch.NumField
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

lemma resField3_d (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree) :
    (resField3 inp i).d = ((resFactors3 inp).getD i 0).natDegree := by
  unfold resField3; rw [dite_eq_left_of_eq_true (eq_true h2)]; rfl

section HU

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **One coordinate's `hu`.** -/
theorem rb_hu_core3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors3 inp).length)
    (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]
    (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree) (N prec : ℕ) (hprec : 2 ≤ prec)
    (pc : PCert (NF (resField3 inp i)))
    (hpc : prinOfK3 (inp.C.baseChange (NF (resField3 inp i)))
      (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i)))
        (resDivNF3 F Unit inp i).2.1 prec)
      (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default))
        ((resDivNF3 F Unit inp i).2.2.getD k default))) = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resField3 inp i).poly = 0) (p : DPlace Ck L) :
    ((scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfK pc.u (piPow ((supportNK3 F (resField3 inp i)
          (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec).fins.map (·.π))
          pc.aexp)))).order : ℚ) =
      ((resDivNF3 F Unit inp i).1 : ℚ) * (N : ℚ) *
        coordAt (resField3 inp i).d ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  have hτg : (embAt (resField3 inp i) ρ hρ) NF.gen = ρ := embAt_gen _ ρ hρ
  -- the certificate's function
  obtain ⟨⟨B, mc, Bi, mci, hsf⟩, -, hw⟩ := wdivFunK_fibreOfNK3 F inp hS hlen i hi h2 (F (resField3 inp i)).toIrrCert
    prec hprec (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default)))
  have hc := PowCtx3.of_bc (K := NF (resField3 inp i)) inp.C hS.1
  have hchk := prinOfK3_check (inp.C.baseChange (NF (resField3 inp i))) (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec) (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) pc hpc
  obtain ⟨D, E, hD, hE, ha0, hval⟩ := Risch.GC.K.prin_sound_mixed (inp.C.baseChange (NF (resField3 inp i))) B mc Bi mci (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec) (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) (zeroOnK (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec)) pc
    hsf (powBK (inp.C.baseChange (NF (resField3 inp i))).n) (mcPowK (inp.C.baseChange (NF (resField3 inp i)))) hc.hmax hchk
  have hlenu : pc.u.length = inp.C.n := by
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.1.1.1.1.1.1.2
  rw [eval_aeltOfK (resField3 inp i) ρ hρ R pc.u _ hlenu]
  set a := Risch.GC.K.vecL (powBK (inp.C.baseChange (NF (resField3 inp i))).n) (inp.C.baseChange (NF (resField3 inp i))) pc.u /
    algebraMap (Polynomial (NF (resField3 inp i))) (FF (inp.C.baseChange (NF (resField3 inp i)))) (CPolynomial.toPoly (piPow ((supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec).fins.map (·.π)) pc.aexp))
  have ha : Risch.GC.K.aElem (inp.C.baseChange (NF (resField3 inp i))) (powBK (inp.C.baseChange (NF (resField3 inp i))).n) (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 prec) pc = a := rfl
  rw [ha] at ha0 hval
  by_cases hsee : ∃ z : FF (inp.C.baseChange (NF (resField3 inp i))), z ≠ 0 ∧ (p.φ (embRK (NF (resField3 inp i)) R (embAt (resField3 inp i) ρ hρ) z)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dplace_overK (NF (resField3 inp i)) R (embAt (resField3 inp i) ρ hρ) p hsee
    -- the order of `a` at `p`
    have hvQ : Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) Q a = WithZero.exp (-(Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) Q)) := by
      rw [hval Q, congrFun hD Q, congrFun hE Q, wdivFun_zeroOnK, hw]
      simp
    have hord := hQ.2 a _ ha0 hvQ
    -- M2-S19K
    obtain ⟨-, -, -, -, -, -, -, hk19⟩ := resDivNF_spec3 F inp hS hlen i hi h2 (F (resField3 inp i)).toIrrCert
    obtain ⟨b, hb, hmb⟩ := (hk19 k hk).2.2 Ck L R (embAt (resField3 inp i) ρ hρ) p Q e hQ
    rw [hτg] at hb
    rw [hord, ← hb, coordAt_embAt (resField3 inp i) ρ hρ b k]
    -- `wdivFun` at `N·((resDivNF3 F Unit inp i).2.2.getD k default)/(scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default))`, times `(scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default))`, is `N·wdivFun ((resDivNF3 F Unit inp i).2.2.getD k default)`
    have hscale : ((scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) : ℤ) * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) Q = N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) Q := by
      have h1 : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) Q = N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default)) Q :=
        Risch.GC.K.wdivFun_scaleM (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 N _ Q
      have h2' : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) Q = (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default)) Q := by
        conv_lhs => rw [← scaleM_divMults ((resDivNF3 F Unit inp i).2.2.getD k default)]
        exact Risch.GC.K.wdivFun_scaleM (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) _ Q
      rw [h1, h2']; ring
    have hscaleQ : ((scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF3 F Unit inp i).2.2.getD k default)) ((resDivNF3 F Unit inp i).2.2.getD k default))) Q : ℚ) =
        (N : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i))) (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default) Q : ℚ) := by exact_mod_cast hscale
    unfold coordK
    push_cast
    linear_combination (e : ℚ) * hscaleQ - (N : ℚ) * hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (embR R z)).order = 0 := fun z hz => by
      rw [← embRK_bcMap (NF (resField3 inp i)) R (embAt (resField3 inp i) ρ hρ) z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen₀ R p hq0]
    have h0 : avgOver ρ (0 : Ck) = 0 := by
      have := avgOver_rat ρ 0; simpa using this
    rw [h0, coordAt_zero (resField3 inp i) ρ hρ]
    simp


end HU

/-- In the final branch, a nonlinear factor's run is an `ok` of `rbFactor`. -/
lemma rb_final_ok3 (J : AlgInput) (h : kumSqf J.C = true) (f : PQ) (hf : superF J.C = some f) (i : ℕ)
    (hno : (rbAt3 J h f hf i).isNoOrder = false) (hnp : (rbAt3 J h f hf i).isNotPrin = false)
    (h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree) :
    ∃ (hc : 2 ≤ ((resFactors3 J).getD i 0).natDegree ∧
        checkIrrZ ((resFactors3 J).getD i 0) (zcertOf ((resFactors3 J).getD i 0)) = true)
      (m N : ℕ) (gs : List ℕ) (us : List AElt),
      @rbFactor3 J i (factResField3 J i hc.1 hc.2) h f hf (@lenInf3_resDivNFU3 F2 J i (factResField3 J i hc.1 hc.2) h f hf) = .ok m N gs us ∧
      rbAt3 J h f hf i = .ok m N gs us := by
  unfold rbAt3 at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · refine ⟨hc, ?_⟩
    cases hrb : @rbFactor3 J i (factResField3 J i hc.1 hc.2) h f hf (@lenInf3_resDivNFU3 F2 J i (factResField3 J i hc.1 hc.2) h f hf) with
    | noOrder => rw [hrb] at hno; cases hno
    | notPrin => rw [hrb] at hnp; cases hnp
    | ok m N gs us => exact ⟨m, N, gs, us, rfl, rfl⟩
  · exact absurd h2 (by omega)
  · cases hno

/-- Every run's `m` and `N` are nonzero. -/
lemma rbAt3_mN (J : AlgInput) (hS : S2K J) (hlen : J.num.length ≤ J.C.n) (h : kumSqf J.C = true)
    (f : PQ) (hf : superF J.C = some f) (i : ℕ) (hi : i < (resFactors3 J).length) :
    (rbAt3 J h f hf i).mOf ≠ 0 ∧ (rbAt3 J h f hf i).NOf ≠ 0 := by
  unfold rbAt3
  split_ifs with hc hlin
  · have := factResField3 J i hc.1 hc.2
    cases hrb : rbFactor3 J i h f hf (lenInf3_resDivNFU3 F2 J i h hf) with
    | noOrder => exact ⟨one_ne_zero, one_ne_zero⟩
    | notPrin => exact ⟨one_ne_zero, one_ne_zero⟩
    | ok m N gs us =>
      obtain ⟨hm, hN, -⟩ := rbFactor3_ok J i h f hf _ hrb
      have := fact_bc3 J.C h (resField3 J i)
      obtain ⟨-, -, -, -, hm1, -⟩ := resDivNF_spec3 F2 J hS hlen i hi hc.1 (F2 (resField3 J i)).toIrrCert
      rw [resDivNF3_unit] at hm1
      rw [resDivNFC3_eq] at hm
      exact ⟨by simp only [RBOut.mOf]; omega, by simp only [RBOut.NOf]; omega⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩

/-- One coordinate of a nonlinear factor, in the final branch: its certificate and log argument. -/
lemma rb_entry3 (J : AlgInput) (hSJ : S2K J) (hlenJ : J.num.length ≤ J.C.n) (f : PQ)
    (hf : superF J.C = some f) (i : ℕ) (hi : i < (resFactors3 J).length)
    (h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree) [Fact (Irreducible (resField3 J i).poly)]
    (hno : (rbAt3 J hSJ.1 f hf i).isNoOrder = false) (hnp : (rbAt3 J hSJ.1 f hf i).isNotPrin = false)
    (k : ℕ) (hk : k < ((resFactors3 J).getD i 0).natDegree) :
    ∃ (N prec : ℕ) (pc : PCert (NF (resField3 J i))), 2 ≤ prec ∧
      prinOfK3 (J.C.baseChange (NF (resField3 J i)))
        (supportNK3 F2 (resField3 J i) (J.C.baseChange (NF (resField3 J i))) (resDivNFU3' F2 J i).2.1 prec)
        (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFU3' F2 J i).2.2.getD k default))
          ((resDivNFU3' F2 J i).2.2.getD k default))) = some pc ∧
      (rbAt3 J hSJ.1 f hf i).usOf.getD k default = aeltOfK pc.u (piPow ((supportNK3 F2 (resField3 J i)
        (J.C.baseChange (NF (resField3 J i))) (resDivNFU3' F2 J i).2.1 prec).fins.map (·.π)) pc.aexp) ∧
      (rbAt3 J hSJ.1 f hf i).gsOf.getD k 1 = scaleOf ((resDivNFU3' F2 J i).2.2.getD k default) ∧
      (rbAt3 J hSJ.1 f hf i).mOf = (resDivNFU3' F2 J i).1 ∧ (rbAt3 J hSJ.1 f hf i).NOf = N := by
  obtain ⟨hc, m, N, gs, us, hrb, hat⟩ := rb_final_ok3 J hSJ.1 f hf i hno hnp h2
  have hrb' : rbFactor3 J i hSJ.1 f hf (lenInf3_resDivNFU3 F2 J i hSJ.1 hf) = .ok m N gs us := hrb
  obtain ⟨hm, -, hgs, hlenus, prec, hprec, hpcs⟩ := rbFactor3_ok J i hSJ.1 f hf _ hrb'
  rw [resDivNFC3_eq] at hm hgs hlenus hprec hpcs
  have := fact_bc3 J.C hSJ.1 (resField3 J i)
  obtain ⟨-, -, -, -, -, -, hlenD, -⟩ := resDivNF_spec3 F2 J hSJ hlenJ i hi h2 (F2 (resField3 J i)).toIrrCert
  rw [resDivNF3_unit] at hlenD
  have hkD : k < (resDivNFU3' F2 J i).2.2.length := by rw [hlenD]; exact hk
  have hne : (resDivNFU3' F2 J i).2.2 ≠ [] := by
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
theorem rbBranch3_notElem (inp : AlgInput) (hS : S2K inp)
    (hR : isMonoZ (resPoly3 (red inp)) = false)
    (hnl : ∃ Ri ∈ resFactors3 (red inp), 2 ≤ Ri.natDegree)
    (h : rbBranch3 inp (red inp) = .notElementary) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2K_red hS
  have hlenJ := length_red inp
  obtain ⟨hnd, hspec⟩ := resFactors_spec3 (red inp) hSJ.1 hSJ.2 hR
  have hmem_i : ∀ i, i < (resFactors3 (red inp)).length →
      (resFactors3 (red inp)).getD i 0 ∈ resFactors3 (red inp) := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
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
  · -- a `notPrin` factor
    obtain ⟨o, ho, hop⟩ := List.any_eq_true.1 hnp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hi
    unfold rbAt3 at hop
    split_ifs at hop with hc hlin
    · have := factResField3 (red inp) i hc.1 hc.2
      cases hrb : rbFactor3 (red inp) i hSJ.1 f hf (lenInf3_resDivNFU3 F2 (red inp) i hSJ.1 hf) with
      | ok m N gs us => rw [hrb] at hop; cases hop
      | noOrder => rw [hrb] at hop; cases hop
      | notPrin =>
        cases hA : basePt3 (red inp).C with
        | some xy => exact rb_notPrin_base3 inp hS i hi hc.1 f hf xy.1 xy.2 hA hrb R
        | none => exact rb_notPrin_A3 inp hS i hi hc.1 f hf hA hrb R
    · cases hop
    · cases hop
  · -- the remainder
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    set outs := (List.range (resFactors3 (red inp)).length).map (rbAt3 (red inp) hSJ.1 f hf) with houts
    have hout : ∀ i, i < (resFactors3 (red inp)).length →
        (rbAt3 (red inp) hSJ.1 f hf i).isNoOrder = false ∧ (rbAt3 (red inp) hSJ.1 f hf i).isNotPrin = false :=
      fun i hi => by
        have hm : rbAt3 (red inp) hSJ.1 f hf i ∈ outs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
        exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    have hget : ∀ {β : Type} (g : RBOut → β) (d : β) (i : ℕ), i < (resFactors3 (red inp)).length →
        (outs.map g).getD i d = g (rbAt3 (red inp) hSJ.1 f hf i) := fun g d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa [outs] using hi)]; simp [outs]
    have houtsLen : outs.length = (resFactors3 (red inp)).length := by simp [outs]
    clear_value outs
    -- the block conditions, for every realization of `J`
    have hblk : ∀ {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R₁ : AlgReal (red inp) Ck L),
        ∀ b ∈ logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
          (outs.map RBOut.usOf), ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
          R₁.kx ρ cu.2.den ≠ 0 ∧ R₁.eval ρ cu.2 ≠ 0 := by
      intro Ck L _ _ _ _ _ _ _ R₁ b hb ρ hρ cu hcu
      obtain ⟨i, hi, h2, rfl⟩ := mem_logBlocks3 hb
      obtain ⟨hm, -, -, -⟩ := hspec _ (hmem_i i hi)
      obtain ⟨k, hk, hcu2⟩ : ∃ k < ((resFactors3 (red inp)).getD i 0).natDegree,
          cu.2 = ((outs.map RBOut.usOf).getD i []).getD k default := by
        unfold logEntries at hcu
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
        exact ⟨k, List.mem_range.1 hk, rfl⟩
      rw [hcu2, hget _ _ i hi]
      have hc : 2 ≤ ((resFactors3 (red inp)).getD i 0).natDegree ∧
          checkIrrZ ((resFactors3 (red inp)).getD i 0) (zcertOf ((resFactors3 (red inp)).getD i 0)) = true := by
        obtain ⟨hc, -⟩ := rb_final_ok3 (red inp) hSJ.1 f hf i (hout i hi).1 (hout i hi).2 h2; exact hc
      have := factResField3 (red inp) i hc.1 hc.2
      obtain ⟨N, prec, pc, hprec, hpc, hu, -, -, -⟩ :=
        rb_entry3 (red inp) hSJ hlenJ f hf i hi h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hu]
      have hρ' : aeval ρ (resField3 (red inp) i).poly = 0 := by
        rw [resField3_poly (red inp) i h2 hm, aeval_def]
        exact cval_of_mem_rootsZ (fun h0 => by
          rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
      have := fact_bc3 (red inp).C hSJ.1 (resField3 (red inp) i)
      have hb3 := rb_block_ne3 F2 (red inp) hSJ hlenJ i hi h2 _ prec hprec pc
        (by rw [resDivNF3_unit]; exact hpc) R₁ ρ hρ'
      rw [resDivNF3_unit] at hb3
      exact hb3
    refine remTail_notElem3 hS.1 hS.2 _ R (hblk R.toRed) ?_ h
    -- the remainder is residue-free: M2-S17 and M2-S18
    intro Ck' L' _ _ _ _ _ _ _ R₀ p
    let R₁ : AlgReal (red inp) Ck' L' := R₀.ofRem
    have hed := remBlocks_d_ne3 hSJ.1 hSJ.2 (logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)) R₁ (hblk R₁)
    have e1 : R₀.gVal = (R₁.toRem (bReduce (remBlocks (red inp) (logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf))))).gVal := rfl
    rw [e1, gVal_remIn_bReduce_E (checkEis_eisOf_kum _ hSJ.1) R₁ _ hed, M2.gVal_remBlocks3 hSJ.1 hSJ.2 hlenJ (logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)) R₁ (hblk R₁)]
    have e2 : R₁.gVal - ((logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)).map (blockVal R₁)).sum - (g0Val R₁ - (R₁.eval 0 (ratV2 (red inp)))′) =
        (R₁.gVal - g0Val R₁ - ((logBlocks3 (red inp) cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)).map (blockVal R₁)).sum) + (R₁.eval 0 (ratV2 (red inp)))′ := by ring
    rw [e2, DPlace.res_add, DPlace.res_deriv, add_zero]
    -- M2-S17
    obtain ⟨cs', hcs', hchk⟩ := psiOf_spec F2 (resFactors3 (red inp)) hnd
      (fun Ri hRi => ⟨(hspec Ri hRi).1, (hspec Ri hRi).2.1⟩)
    rw [hcs] at hcs'
    obtain rfl := Option.some.inj hcs'
    refine logBlocks_res3 F2 (red inp) hSJ hlenJ cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) ?_ R₁ p
    · by_cases hi : i < (resFactors3 (red inp)).length
      · rw [hget _ _ i hi]; exact (rbAt3_mN (red inp) hSJ hlenJ hSJ.1 f hf i hi).1
      · rw [List.getD_eq_default _ _ (by simpa [houtsLen] using hi)]; exact one_ne_zero
    · by_cases hi : i < (resFactors3 (red inp)).length
      · rw [hget _ _ i hi]; exact (rbAt3_mN (red inp) hSJ hlenJ hSJ.1 f hf i hi).2
      · rw [List.getD_eq_default _ _ (by simpa [houtsLen] using hi)]; exact one_ne_zero
    · intro Ck L _ _ _ _ _ _ _ R₂ i hi h2 k hk ρ hρ q
      obtain ⟨hm, -, -, -⟩ := hspec _ (hmem_i i hi)
      have hc : 2 ≤ ((resFactors3 (red inp)).getD i 0).natDegree ∧
          checkIrrZ ((resFactors3 (red inp)).getD i 0) (zcertOf ((resFactors3 (red inp)).getD i 0)) = true := by
        obtain ⟨hc, -⟩ := rb_final_ok3 (red inp) hSJ.1 f hf i (hout i hi).1 (hout i hi).2 h2; exact hc
      have := factResField3 (red inp) i hc.1 hc.2
      have := fact_bc3 (red inp).C hSJ.1 (resField3 (red inp) i)
      obtain ⟨N, prec, pc, hprec, hpc, hu, hgs, hmm, hNN⟩ :=
        rb_entry3 (red inp) hSJ hlenJ f hf i hi h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hu, hgs, hmm, hNN]
      have hρ' : aeval ρ (resField3 (red inp) i).poly = 0 := by
        rw [resField3_poly (red inp) i h2 hm, aeval_def]
        exact cval_of_mem_rootsZ (fun h0 => by
          rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
      have := rb_hu_core3 F2 (red inp) hSJ hlenJ i hi h2 k hk N prec hprec pc
        (by rw [resDivNF3_unit]; exact hpc) R₂ ρ hρ' q
      rw [resDivNF3_unit] at this
      rwa [resField3_d (red inp) i h2] at this

end Risch.AlgC.M3
