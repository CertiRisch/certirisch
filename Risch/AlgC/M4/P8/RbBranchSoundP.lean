import Risch.AlgC.M4.P8.RbHuP
import Risch.AlgC.M4.P8.RemBlocksValP
import Risch.AlgC.M4.P7.RatTailP
import Risch.AlgC.M2.RB.RemTailNE

/-!
# ADR 0062 P8-S4 `rbBranchP_holds`: the R-B path on class P is sound

* `hasElem_sub_blocks`: subtracting log blocks does not change elementarity;
* `remTailBP_integral`, `remTailBP_notElem`: P5's `residueFreeP` on the remainder `g − Σ blockVal` (residue-free by
  the branch) gives a true answer for `g` (P7's `ratTailP_holds` over a block list; `gVal_remBlocksP`);
* `rb_final_okP`, `rbAtP_mN`, `rb_entryP`: in the final branch every nonlinear factor's run is `ok`, with its
  certificates (`rbFactorP_ok`);
* `rbBranchP_holds`: `notPrin` by `rb_notPrinP`; the remainder's answers by the tail, the blocks' conditions by
  `rb_block_neP`, and the remainder's residue-freeness by `logBlocks_resP` with `rb_hu_coreP`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField
open scoped Differential

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

lemma hasElem_sub_blocks {J : AlgInput} (R : AlgReal J Ck L) (X : L) (bs : List (PQ × List (PQ × AElt))) :
    HasElementaryIntegralAnyConstants L (X - (bs.map (blockVal R)).sum) ↔ HasElementaryIntegralAnyConstants L X := by
  induction bs generalizing X with
  | nil => simp
  | cons b t ih =>
    rw [List.map_cons, List.sum_cons, show X - (blockVal R b + (t.map (blockVal R)).sum) =
      (X - (t.map (blockVal R)).sum) - blockVal R b by ring, hasElem_sub_blockVal, ih]

/-- A certificate's log argument has `n` numerator rows. -/
lemma prinOfP_u_len {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (C : Curve K)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K) (h : prinOfP C s m = some pc) : pc.u.length = C.n := by
  have hchk := prinOfP_check C s m pc h
  simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
  exact hchk.1.1.1.1.1.1.2

section Tail

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]

lemma gVal_remTailB (hC : ClassP inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (hblk : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L), ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
        R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) (R : AlgReal inp Ck L) :
    (bReduce (remBlocksP inp bs)).d ≠ 0 ∧
      (R.toRem (bReduce (remBlocksP inp bs))).gVal = R.gVal - (bs.map (blockVal R)).sum := by
  obtain ⟨hd', hv⟩ := gVal_remBlocksP hC hd bs R (hblk Ck L R) hlen
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_P R hC _ hd'
  refine ⟨hbd, ?_⟩
  rw [gVal_remIn_P R hC, hbv, ← gVal_remIn_P R hC, hv]

lemma remTailB_rf (hC : ClassP inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (hblk : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L), ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
        R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n)
    (hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res (R.gVal - (bs.map (blockVal R)).sum) = 0) :
    ResidueFree (remIn inp (bReduce (remBlocksP inp bs))) := by
  intro Ck' L' _ _ _ _ _ _ _ R' p
  have h := (gVal_remTailB hC hd bs hblk hlen (ofRemP R')).2
  rw [toRem_ofRemP] at h
  rw [h]
  exact hres Ck' L' (ofRemP R') p

/-- **The tail's `integral` answer holds.** -/
theorem remTailB_integral (hC : ClassP inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (hmi : ∀ b ∈ bs, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1))
    (hblk : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L), ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
        R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n)
    (hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res (R.gVal - (bs.map (blockVal R)).sum) = 0)
    (a : AlgAntider2) (ha : P5.residueFreeP (remIn inp (bReduce (remBlocksP inp bs))) = .integral a)
    (R : AlgReal inp Ck L) : (AlgResult2.integral ⟨a.v, a.blocks ++ bs⟩ : AlgResult2 inp).Holds R := by
  obtain ⟨hd', hg⟩ := gVal_remTailB hC hd bs hblk hlen R
  have hJ := P5.residueFreeP_holds (R.toRem (bReduce (remBlocksP inp bs))) hC hd' (remTailB_rf hC hd bs hblk hlen hres)
  rw [ha] at hJ
  obtain ⟨hmi', hden, hblk', hval⟩ := hJ
  refine ⟨fun b hb => ?_, hden, fun b hb ρ hρ cu hcu => ?_, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact hmi' b hb
    · exact hmi b hb
  · rcases List.mem_append.1 hb with hb | hb
    · exact hblk' b hb ρ hρ cu hcu
    · exact hblk Ck L R b hb ρ hρ cu hcu
  · have hval' : (R.toRem (bReduce (remBlocksP inp bs))).gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum :=
      hval
    rw [hg] at hval'
    rw [List.map_append, List.sum_append, ← add_assoc, ← hval']
    ring

/-- **The tail's `notElementary` answer holds.** -/
theorem remTailB_notElem (hC : ClassP inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (hblk : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L), ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
        R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n)
    (hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res (R.gVal - (bs.map (blockVal R)).sum) = 0)
    (ha : P5.residueFreeP (remIn inp (bReduce (remBlocksP inp bs))) = .notElementary)
    (R : AlgReal inp Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  obtain ⟨hd', hg⟩ := gVal_remTailB hC hd bs hblk hlen R
  have hJ := P5.residueFreeP_holds (R.toRem (bReduce (remBlocksP inp bs))) hC hd' (remTailB_rf hC hd bs hblk hlen hres)
  rw [ha] at hJ
  intro hel
  apply hJ
  show HasElementaryIntegralAnyConstants L (R.toRem (bReduce (remBlocksP inp bs))).gVal
  rw [hg]
  exact (hasElem_sub_blocks R R.gVal bs).2 hel

end Tail

section Branch

lemma resDivPK_m_pos (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    (i N : ℕ) [Fact (Irreducible (resFieldP inp i).poly)] : 1 ≤ (resDivPK F S₀ inp i N).1 :=
  M1.denLcmL_pos _

/-- In the final branch, a nonlinear factor's run is an `ok` of `rbFactorP`. -/
lemma rb_final_okP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ)
    (hno : (rbAtP inp hC i).isNoOrder = false) (hnp : (rbAtP inp hC i).isNotPrin = false)
    (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree) :
    ∃ (hc : 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
        checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true)
      (m N : ℕ) (gs : List ℕ) (us : List AElt),
      @rbFactorP inp hC i (factResFieldP inp i hc.1 hc.2) = .ok m N gs us ∧ rbAtP inp hC i = .ok m N gs us := by
  unfold rbAtP at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · refine ⟨hc, ?_⟩
    cases hrb : @rbFactorP inp hC i (factResFieldP inp i hc.1 hc.2) with
    | noOrder => rw [hrb] at hno; cases hno
    | notPrin => rw [hrb] at hnp; cases hnp
    | ok m N gs us => exact ⟨m, N, gs, us, rfl, rfl⟩
  · exact absurd h2 (by omega)
  · cases hno

/-- Every run's `m` and `N` are nonzero. -/
lemma rbAtP_mN (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) :
    (rbAtP inp hC i).mOf ≠ 0 ∧ (rbAtP inp hC i).NOf ≠ 0 := by
  unfold rbAtP
  split_ifs with hc hlin
  · haveI := factResFieldP inp i hc.1 hc.2
    cases hrb : rbFactorP inp hC i with
    | noOrder => exact ⟨one_ne_zero, one_ne_zero⟩
    | notPrin => exact ⟨one_ne_zero, one_ne_zero⟩
    | ok m N gs us =>
      obtain ⟨hm, hN, -⟩ := rbFactorP_ok inp hC i hrb
      have := resDivPK_m_pos F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
      exact ⟨by simp only [RBOut.mOf]; omega, by simp only [RBOut.NOf]; omega⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩

/-- One coordinate of a nonlinear factor, in the final branch: its certificate and log argument. -/
lemma rb_entryP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree)
    [Fact (Irreducible (resFieldP inp i).poly)]
    (hno : (rbAtP inp hC i).isNoOrder = false) (hnp : (rbAtP inp hC i).isNotPrin = false)
    (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) :
    ∃ (N prec : ℕ) (pc : PCert (NF (resFieldP inp i))),
      prinOfP (inp.C.baseChange (NF (resFieldP inp i)))
        (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec)
        (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))) = some pc ∧
      (rbAtP inp hC i).usOf.getD k default = aeltOfK pc.u (piPow ((supportPK F2.factorSystemNF (resFieldP inp i)
        Risch.GC.K.irrQZ inp prec).fins.map (·.π)) pc.aexp) ∧
      (rbAtP inp hC i).gsOf.getD k 1 = scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default) ∧
      (rbAtP inp hC i).mOf = (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).1 ∧ (rbAtP inp hC i).NOf = N := by
  obtain ⟨hc, m, N, gs, us, hrb, hat⟩ := rb_final_okP inp hC i hno hnp h2
  have hrb' : rbFactorP inp hC i = .ok m N gs us := hrb
  obtain ⟨hm, -, hgs, hlenus, prec, hpcs⟩ := rbFactorP_ok inp hC i hrb'
  have hkD : k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length := by
    rw [resDivPK_length]; exact hk
  obtain ⟨pc, hpc, hu⟩ := hpcs k hkD
  refine ⟨N, prec, pc, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hat]; exact hu
  · rw [hat]; simp only [RBOut.gsOf, hgs]
    rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getD_eq_getElem _ _ hkD]
  · rw [hat]; simp only [RBOut.mOf, hm]
  · rw [hat]; rfl

/-- **P8-S4 `rbBranchP_holds`**: on class P with `den ≠ 0` and a nonlinear residue factor, every answer of the R-B
path holds. -/
theorem rbBranchP_holds (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ resFactorsP inp, 2 ≤ Ri.natDegree) (R : AlgReal inp Ck L) : (rbBranchP inp hC).Holds R := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  obtain ⟨hnd, hspec⟩ := resFactorsP_spec inp
  have hmem_i : ∀ i, i < (resFactorsP inp).length → (resFactorsP inp).getD i 0 ∈ resFactorsP inp := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hroot : ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (i : ℕ), i < (resFactorsP inp).length →
      2 ≤ ((resFactorsP inp).getD i 0).natDegree → ∀ ρ ∈ rootsZ Ck ((resFactorsP inp).getD i 0),
      aeval ρ (resFieldP inp i).poly = 0 := by
    intro Ck _ _ _ i hi h2 ρ hρ
    obtain ⟨hm, -, -, -⟩ := hspec _ (hmem_i i hi)
    rw [resFieldP_poly inp i h2 hm, aeval_def]
    exact cval_of_mem_rootsZ (fun h0 => by
      rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm) hρ
  unfold rbBranchP
  split
  · trivial
  rename_i cs hcs
  dsimp only
  split_ifs with hno hnp
  · trivial
  · -- a `notPrin` factor
    obtain ⟨o, ho, hop⟩ := List.any_eq_true.1 hnp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    unfold rbAtP at hop
    split_ifs at hop with hc hlin
    · haveI := factResFieldP inp i hc.1 hc.2
      cases hrb : rbFactorP inp hC i with
      | ok m N gs us => rw [hrb] at hop; cases hop
      | noOrder => rw [hrb] at hop; cases hop
      | notPrin => exact rb_notPrinP inp hC hd i hrb R
    · cases hop
    · cases hop
  · -- the remainder
    simp only [Bool.not_eq_true, List.any_eq_false] at hno hnp
    set outs := (List.range (resFactorsP inp).length).map (rbAtP inp hC) with houts
    have hout : ∀ i, i < (resFactorsP inp).length →
        (rbAtP inp hC i).isNoOrder = false ∧ (rbAtP inp hC i).isNotPrin = false := fun i hi => by
      have hm : rbAtP inp hC i ∈ outs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    have hget : ∀ {β : Type} (g : RBOut → β) (d : β) (i : ℕ), i < (resFactorsP inp).length →
        (outs.map g).getD i d = g (rbAtP inp hC i) := fun g d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa [outs] using hi)]; simp [outs]
    have houtsLen : outs.length = (resFactorsP inp).length := by simp [outs]
    clear_value outs
    set lb := logBlocksP inp cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
      (outs.map RBOut.usOf) with hlb
    -- an entry of a block is a certificate's log argument
    have hcu_of : ∀ b ∈ lb, ∀ cu ∈ b.2, ∃ i < (resFactorsP inp).length, 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
        b.1 = (resFactorsP inp).getD i 0 ∧ ∃ k < ((resFactorsP inp).getD i 0).natDegree,
          cu.2 = ((outs.map RBOut.usOf).getD i []).getD k default := by
      intro b hb cu hcu
      obtain ⟨i, hi, h2, rfl⟩ := mem_logBlocksP hb
      unfold logEntries at hcu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcu
      exact ⟨i, hi, h2, rfl, k, List.mem_range.1 hk, rfl⟩
    have hfi : ∀ i, i < (resFactorsP inp).length → 2 ≤ ((resFactorsP inp).getD i 0).natDegree →
        2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
          checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true := fun i hi h2 =>
      (rb_final_okP inp hC i (hout i hi).1 (hout i hi).2 h2).1
    have hmi : ∀ b ∈ lb, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1) := by
      intro b hb
      obtain ⟨i, hi, -, rfl⟩ := mem_logBlocksP hb
      exact ⟨(hspec _ (hmem_i i hi)).1, (hspec _ (hmem_i i hi)).2.1⟩
    have hblk : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
        [CharZero L] (R₁ : AlgReal inp Ck L), ∀ b ∈ lb, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
          R₁.kx ρ cu.2.den ≠ 0 ∧ R₁.eval ρ cu.2 ≠ 0 := by
      intro Ck L _ _ _ _ _ _ _ R₁ b hb ρ hρ cu hcu
      obtain ⟨i, hi, h2, hb1, k, hk, hcu2⟩ := hcu_of b hb cu hcu
      rw [hb1] at hρ
      rw [hcu2, hget _ _ i hi]
      have hc := hfi i hi h2
      haveI := factResFieldP inp i hc.1 hc.2
      haveI := fact_irr_bc (resFieldP inp i) inp hC
      obtain ⟨N, prec, pc, hpc, hu, -, -, -⟩ := rb_entryP inp hC i h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hu]
      exact rb_block_neP inp hC i _ prec pc hpc R₁ ρ (hroot i hi h2 ρ hρ)
    have hlen : ∀ b ∈ lb, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n := by
      intro b hb cu hcu
      obtain ⟨i, hi, h2, -, k, hk, hcu2⟩ := hcu_of b hb cu hcu
      rw [hcu2, hget _ _ i hi]
      have hc := hfi i hi h2
      haveI := factResFieldP inp i hc.1 hc.2
      obtain ⟨N, prec, pc, hpc, hu, -, -, -⟩ := rb_entryP inp hC i h2 (hout i hi).1 (hout i hi).2 k hk
      rw [hu, aeltOfK, List.length_map, prinOfP_u_len _ _ _ pc hpc]
      rfl
    have hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
        [CharZero L] (R₂ : AlgReal inp Ck L) (p : DPlace Ck L), p.res (R₂.gVal - (lb.map (blockVal R₂)).sum) = 0 := by
      intro Ck L _ _ _ _ _ _ _ R₂ p
      obtain ⟨cs', hcs', hchk⟩ := psiOf_spec F2.factorSystemNF (resFactorsP inp) hnd
        (fun Ri hRi => ⟨(hspec Ri hRi).1, (hspec Ri hRi).2.1⟩)
      rw [hcs] at hcs'
      obtain rfl := Option.some.inj hcs'
      refine logBlocks_resP F2.factorSystemNF hC hd cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) ?_ R₂ p
      · by_cases hi : i < (resFactorsP inp).length
        · rw [hget _ _ i hi]; exact (rbAtP_mN inp hC i).1
        · rw [List.getD_eq_default _ _ (by simpa [houtsLen] using hi)]; exact one_ne_zero
      · by_cases hi : i < (resFactorsP inp).length
        · rw [hget _ _ i hi]; exact (rbAtP_mN inp hC i).2
        · rw [List.getD_eq_default _ _ (by simpa [houtsLen] using hi)]; exact one_ne_zero
      · intro Ck L _ _ _ _ _ _ _ R₃ i hi h2 k hk ρ hρ q
        have hc := hfi i hi h2
        haveI := factResFieldP inp i hc.1 hc.2
        haveI := fact_irr_bc (resFieldP inp i) inp hC
        obtain ⟨N, prec, pc, hpc, hu, hgs, hmm, hNN⟩ := rb_entryP inp hC i h2 (hout i hi).1 (hout i hi).2 k hk
        rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hu, hgs, hmm, hNN]
        have := rb_hu_coreP inp hC hd i k hk N prec pc hpc R₃ ρ (hroot i hi h2 ρ hρ) q
        rwa [resFieldP_d inp i h2] at this
    split
    · rename_i a ha
      exact remTailB_integral hC hd lb hmi hblk hlen hres a ha R
    · rename_i ha
      exact remTailB_notElem hC hd lb hblk hlen hres ha R
    · trivial

end Branch


end Risch.AlgC.M4.P8
