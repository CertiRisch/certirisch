import Risch.GC.C6c.SemTail1

/-!
# ADR 0065 C6c-6, toward S12: a `Kᵢ` log argument's order (class P's `rb_hu_coreP` for class C)

* `eval_aeltOfBK_aElem`: a `prinOfC` certificate's log argument `aeltOfBK u δ`, read at a root `ρ` of `Kᵢ`'s modulus,
  is the certified function `aElem` through `embRK` at `τ_ρ` (generic in `P`).
* `hu_coreC`: when the certificate is for `Δₖ/gₖ` on `resDivCK`'s support (lifted), its order at every `DPlace` is
  `(m/gₖ)·coord_k(avg res g)`: over a `Kᵢ`-place `Q` (`dplace_overK`) it is `e·(Δₖ/gₖ)(Q)` (`prinOfC_sound`,
  `liftSuppC_spec`), which S2 (`resDivCK_res`) reads as the averaged residue's coordinate; elsewhere both sides are `0`
  (`res_unseen_C`).
* `rbAt_hu`: the same for the run's outcome `rbAtC0 … i` in the final branch (`mOf`, `NOf = 1`, `gsOf`, `usOf`).
* `logBlocks_resC`: the log blocks carry the residues, given the span of the factors' roots.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicST2 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Tail

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- A certificate's log argument at a root `ρ` is the certified function through `embRK` at `τ_ρ`. -/
theorem eval_aeltOfBK_aElem (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W)
    {B : OrderBasis (NF P)} {mc : MaxCert (NF P)} {Bs : OrderBasis (NF P)} {mcs : MaxCert (NF P)}
    {s : Risch.GC.K.WSuppK (NF P) W} (hs : Risch.GC.K.SuppFacts S (inp.C.baseChange (NF P)) B mc Bs mcs s)
    (pc : PCert (NF P)) (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ P.poly = 0) :
    R.eval ρ (aeltOfBK inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)) =
      embRK (NF P) R (embAt P ρ hρ) (Risch.GC.K.aElem (inp.C.baseChange (NF P)) B s pc) := by
  have hmaxK := hs.fin
  show R.eval ρ (aeltOfK _ _) = _
  rw [eval_aeltOfK_yval P ρ hρ R]
  congr 1
  have hD : CPolynomial.toPoly (denExcept B inp.C.n inp.C.n) ≠ 0 :=
    Risch.GC.K.toPoly_denAll_ne_zero hmaxK
  have hmul : Risch.GC.K.vecL B (inp.C.baseChange (NF P)) pc.u *
      algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
        (CPolynomial.toPoly (denExcept B inp.C.n inp.C.n)) =
      Risch.GC.K.yval (inp.C.baseChange (NF P)) (numPolyL B inp.C.n pc.u) :=
    Risch.GC.K.vecL_mul_den hmaxK pc.u
  have hinj := FaithfulSMul.algebraMap_injective (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
  have hD' : algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
      (CPolynomial.toPoly (denExcept B inp.C.n inp.C.n)) ≠ 0 := (map_ne_zero_iff _ hinj).2 hD
  rw [Risch.GC.K.aElem, ← hmul, CPolynomial.toPoly_mul, map_mul]
  field_simp

/-- `Kᵢ`'s degree is the factor's degree. -/
lemma resFieldC_d (C : Curve) (B : OrderBasis) (mc : MaxCert) (r : BElt) (i : ℕ)
    (h2 : 2 ≤ ((C6a.resFactorsC C B mc r).getD i 0).natDegree) :
    (C6a.resFieldC C B mc r i).d = ((C6a.resFactorsC C B mc r).getD i 0).natDegree := by
  have hr : C6a.resFieldC C B mc r i = nfParams ((C6a.resFactorsC C B mc r).getD i 0) h2 := by
    unfold C6a.resFieldC; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; rfl

/-- **The order of a certificate's log argument** (class P's `rb_hu_coreP`). -/
theorem hu_coreC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (N : ℕ) (Bi' : OrderBasis (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (δ' : List ℤ)
    (pc : PCert (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
    (hpc : prinOfC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
      (MaxCert.bc mc) Bi' δ' (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s N)
      (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly = 0)
    (p : DPlace Ck L) :
    ((scaleOf (mDs.getD k default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfBK inp.C.n (OrderBasis.bc B) pc.u
          (piPow ((liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s N).fins.map
            (·.π)) pc.aexp)))).order : ℚ) =
      (m : ℚ) * (1 : ℕ) * coordAt (C6a.resFieldC inp.C B mc (remC inp B mc) i).d ρ (avgOver ρ (p.res R.gVal)) k := by
  classical
  have hτg := embAt_gen (C6a.resFieldC inp.C B mc (remC inp B mc) i) ρ hρ
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s0, mDs', Bi'', mci'', hsome, -, -, hsF, -, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi h2
  rw [hsome] at hs
  cases hs
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec _ _ s hsF N
  obtain ⟨D, E, hD, hE, hPr⟩ := prinOfC_sound _ _ _ _ Bi' _ _ δ' _ hs' _ pc hpc
  have ha0 := hPr.1
  rw [eval_aeltOfBK_aElem _ _ hs' pc R ρ hρ]
  generalize hτ : embAt (C6a.resFieldC inp.C B mc (remC inp B mc) i) ρ hρ = τ at hτg ⊢
  generalize Risch.GC.K.aElem (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
    (OrderBasis.bc B) (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s N) pc = a
    at ha0 hPr ⊢
  by_cases hsee : ∃ z : FF (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))), z ≠ 0 ∧
      (p.φ (embRK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) R τ z)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dplace_overK _ R τ p hsee
    have hvQ : Risch.GC.K.Place.val _ Q a = WithZero.exp (-(Risch.GC.K.wdivFun
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
        (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) Q)) := by
      rw [hPr.2 Q, congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
      simp
    have hord := hQ.2 a _ ha0 hvQ
    obtain ⟨b, hb, hmb⟩ := resDivCK_res hC hA hd i hi h2 hsome k hk R τ p Q e hQ
    rw [hτg] at hb
    rw [hord, ← hb, ← hτ, coordAt_embAt _ ρ hρ b k]
    have hsc : Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
        (mDs.getD k default) Q = (scaleOf (mDs.getD k default) : ℤ) * Risch.GC.K.wdivFun
          (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) Q := by
      conv_lhs => rw [← scaleM_divMults (mDs.getD k default)]
      exact Risch.GC.K.wdivFun_scaleM _ _ _ _ Q
    unfold Risch.AlgC.M2.coordK
    unfold crdK at hmb
    rw [hsc] at hmb
    push_cast at hmb ⊢
    linear_combination -hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (M1.embR R z)).order = 0 := fun z hz => by
      rw [← embRK_bcMap _ R τ z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen_C R p hq0]
    have h0 : avgOver ρ (0 : Ck) = 0 := by
      have := avgOver_rat ρ 0; simpa using this
    rw [h0, coordAt_zero _ ρ hρ]
    simp

/-- **The run's outcome on a nonlinear factor, in the final branch**: each coordinate's log argument has order
`(mOf·NOf/gₖ)·coord_k(avg res g)` at every `DPlace` and root `ρ` of `Rᵢ` (`hu_coreC`). -/
theorem rbAt_hu [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : (rbAtC0 inp B mc Bi δ i).isNoOrder = false) (hnp : (rbAtC0 inp B mc Bi δ i).isNotPrin = false)
    (k : ℕ) (hk : k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))
    (p : DPlace Ck L) :
    (((rbAtC0 inp B mc Bi δ i).gsOf.getD k 1 : ℕ) : ℚ) *
        ((p.φ (R.eval ρ ((rbAtC0 inp B mc Bi δ i).usOf.getD k default))).order : ℚ) =
      ((rbAtC0 inp B mc Bi δ i).mOf : ℚ) * ((rbAtC0 inp B mc Bi δ i).NOf : ℚ) *
        coordAt ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ (avgOver ρ (p.res R.gVal)) k := by
  unfold rbAtC0 at hno hnp ⊢
  dsimp only at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hρ' := aeval_resFieldC hi h2 hρ
    rw [← resFieldC_d inp.C B mc (remC inp B mc) i h2]
    unfold rbFactorC0 at hno hnp ⊢
    dsimp only at hno hnp ⊢
    rcases hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with _ | ⟨m, s, mDs⟩
    · rw [hr] at hno; simp [RBOut.isNoOrder] at hno
    rw [hr] at hno hnp
    dsimp only at hno hnp ⊢
    split_ifs at hno hnp ⊢ with hdeg hall
    · simp [RBOut.isNotPrin] at hnp
    · simp only [RBOut.usOf, RBOut.gsOf, RBOut.mOf, RBOut.NOf]
      obtain ⟨hlenD, -⟩ := suppFacts_resDivCK hC hA hd i hi h2 hr 0
      have hkD : k < mDs.length := by rw [hlenD]; exact hk
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map, List.getElem_map]
      have hsome := List.all_eq_true.1 hall _ (List.getElem_mem (by simpa using hkD))
      rw [List.getElem_map, List.getElem_map] at hsome
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc', hpc', rfl⟩ := Option.map_eq_some_iff.1 hpc
      rw [hpc]
      simp only [Option.getD_some]
      have hmk : mDs[k] = mDs.getD k default := (List.getD_eq_getElem _ _ hkD).symm
      rw [hmk] at hpc' ⊢
      exact hu_coreC hC hA hd i hi h2 hr k hkD _ _ _ pc' hpc' R ρ hρ' p
    · simp [RBOut.isNotPrin] at hnp
  · exact absurd h2 (by omega)
  · simp [RBOut.isNoOrder] at hno

/-- **The log blocks carry the residues** (class P's `logBlocks_resP`, for any list of distinct monic irreducible
factors with a passing `ψ`): if each coordinate's log argument has the order `hu` and the residue lies in the ℚ-span of
the factors' roots (`hspan`), `g − Σ blockVal` has zero residue at `p`. -/
theorem logBlocks_resC (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ Ri ∈ Rs, (CPolynomial.toPoly Ri).Monic ∧ Irreducible (CPolynomial.toPoly Ri)) (cs : List (List PQ))
    (hcs : checkPsi F Rs cs = true) (hnl : ∃ Ri ∈ Rs, 2 ≤ Ri.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0) (R : AlgReal inp Ck L)
    (p : DPlace Ck L)
    (hu : ∀ i, i < Rs.length → 2 ≤ (Rs.getD i 0).natDegree →
      ∀ k < (Rs.getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck (Rs.getD i 0),
      ((gs.getD i []).getD k 1 : ℚ) * ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) * coordAt (Rs.getD i 0).natDegree ρ (avgOver ρ (p.res R.gVal)) k)
    (hspan : p.res R.gVal ∈ Submodule.span ℚ (⋃ Ri ∈ Rs, (rootsZ Ck Ri : Set Ck))) :
    p.res (R.gVal - ((logBlocksC0 Rs cs ms Ns gs us).map (blockVal R)).sum) = 0 := by
  classical
  set v := p.res R.gVal with hv
  have hblock : ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree →
      p.res (blockVal R (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1)
        (Ns.getD i 1) (gs.getD i []) (us.getD i []))) =
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) := by
    intro i hi h2
    rw [blockVal, p.res_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [res_list_sum, logEntries, List.map_map, List.map_map, M2.list_sum_range, psiAt]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact res_entry p R ρ _ _ _ _ (hm i) (hN i) _ _ (hu i hi h2 k (Finset.mem_range.1 hk) ρ hρ)
  have hlin : ∀ i < Rs.length, ¬ 2 ≤ (Rs.getD i 0).natDegree →
      ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v) = 0 := by
    intro i hi h2
    have hmem : Rs.getD i 0 ∈ Rs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hirr := (hRs _ hmem).2
    have h1 : (Rs.getD i 0).natDegree = 1 := by
      have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
      rw [CPolynomial.natDegree_toPoly] at h2 ⊢; omega
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [h1]
    exact checkPsi_linear_zero F Rs cs hcs hnl i hi h1 ρ _
  have hsum : p.res ((logBlocksC0 Rs cs ms Ns gs us).map (blockVal R)).sum = reconE Rs cs v := by
    rw [logBlocksC0, filterMap_map_sum, p.res_sum, reconE]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with h2
    · exact hblock i hi' h2
    · rw [show p.res 0 = 0 from (resHom p).map_zero]; exact (hlin i hi' h2).symm
  rw [res_sub, hsum, checkPsi_sound F Rs hRs cs hcs v hspan, sub_self]

end Tail

end Risch.GC.C6c
