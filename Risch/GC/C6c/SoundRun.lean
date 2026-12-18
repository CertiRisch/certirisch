import Risch.GC.C6c.SoundRem
import Risch.GC.C6c.RunARef
import Risch.GC.C6c.PrinLift

/-!
# ADR 0065 C6c-2-S10 `integrateMC0_holds`: an `integral` answer of the partial genus-0 run holds

The run answers only after `AC.checkAccept` passes (D-C6c12-8, §28.14), so `F` is irreducible over `ℚ(x)`, over every
`Kᵢ(x)`, and over every `Ck(x)` (`SoundIrr`: `CHyp`, C6-3).

* `tail_holds`: `residueFreeC` on the remainder `g − Σ blockVal` (`gVal_remBlocksPC`, `eVal_bReduce_PC`) gives a true
  answer for `g` with the blocks appended (P8's `remTailB_integral`, without residue-freeness: S2 is unconditional);
* `ratBlock_ne`: the rational block's log argument `aeltOfB ⟨u, δ⟩` is nonzero at `z = 0`, with a nonzero
  denominator (`prinOfC_sound` on `resDivC`'s checked support, lifted);
* `rbBlock_ne`: a `Kᵢ` block's log argument `aeltOfBK u δ` is nonzero at every root of `Rᵢ`, with a nonzero
  denominator (`prinOfC_sound` over `Kᵢ` on `resDivCK`'s support, lifted; `embRK`);
* `integrateMC0_holds` (S10).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSRun (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Blocks

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-! ## The tail -/

/-- **The tail's `integral` answer holds** (class C, any blocks meeting the block conditions in `R`). -/
theorem tail_holds {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (hmi : ∀ b ∈ bs, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1))
    (R : AlgReal inp Ck L)
    (hblk : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) (a : AlgAntider2)
    (ha : residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ = .integral a) :
    (AlgResult2.integral ⟨a.v, a.blocks ++ bs⟩ : AlgResult2 inp).Holds R := by
  obtain ⟨hd', hv⟩ := gVal_remBlocksPC hC hd bs R hblk hlen
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_PC R hC _ hd'
  have hg : (R.toRem (bReduce (M4.P8.remBlocksP inp bs))).gVal = R.gVal - (bs.map (blockVal R)).sum := by
    rw [gVal_remIn_PC R hC, hbv, ← gVal_remIn_PC R hC, hv]
  haveI : Fact (Irreducible (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))).C.toPolyK) := ‹_›
  obtain ⟨hb0, hden, hval⟩ := rf_holds (R.toRem (bReduce (M4.P8.remBlocksP inp bs))) hC hA hbd a ha
  have hval' : R.gVal - (bs.map (blockVal R)).sum = (R.eval 0 a.v)′ := by rw [← hg]; exact hval
  refine ⟨fun b hb => ?_, hden, fun b hb ρ hρ cu hcu => ?_, ?_⟩
  · rw [hb0, List.nil_append] at hb; exact hmi b hb
  · rw [hb0, List.nil_append] at hb; exact hblk b hb ρ hρ cu hcu
  · rw [hb0, List.nil_append, ← hval']
    ring

/-! ## The rational block -/

/-- **The rational block's log argument** (`ratBranchC0`): nonzero at `z = 0`, with a nonzero denominator there.
`prinOfC_sound` on `resDivC`'s checked support (`resDivC_spec_hermC`, `checkSupp_facts`), lifted (`liftSuppC_spec`):
the certified function `aElem = u/δ` is nonzero, and `aeltOfB` reads it at `z = 0` (`aeltVal0_aeltOfB`). -/
theorem ratBlock_ne {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ)) (N : ℕ) (m₁ : Mults) (pc : PCert ℚ)
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s N) m₁ = some pc) (R : AlgReal inp Ck L) :
    R.kx 0 (aeltOfB inp.C.n B ⟨pc.u, piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp⟩).den ≠ 0 ∧
      R.eval 0 (aeltOfB inp.C.n B ⟨pc.u, piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp⟩) ≠ 0 := by
  have hB := checkMax_of_accept hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨m', s0, mD, Bi', mci', hsome, -, -, -, -, hchk, -⟩ :=
    C4.resDivC_spec_hermC hB hC.hn hC.hl (gC inp B mc) hd hrat
  have hsF : Risch.GC.K.SuppFacts C4.S inp.C B mc Bi' mci' s := by
    have h' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s0, mD) := hsome
    rw [h'] at hs
    cases hs
    exact Risch.GC.K.checkSupp_facts inp.C hchk
  have hs' := (liftSuppC_spec C4.S inp.C s hsF N).1
  obtain ⟨D, E, -, -, hP⟩ := prinOfC_sound C4.S inp.C B mc Bi Bi' mci' δ _ hs' m₁ pc hpc
  have ha0 := hP.1
  set δp := piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp with hδp
  have haE : Risch.GC.K.aElem inp.C B (liftSuppC inp.C s N) pc =
      BElt.val inp.C B ⟨pc.u, δp⟩ := by
    rw [Risch.GC.K.aElem, val_eq_vecL, div_eq_mul_inv]
  have hδ : δp ≠ 0 := by
    intro h0
    apply ha0
    rw [Risch.GC.K.aElem, ← hδp, h0, CPolynomial.toPoly_zero, map_zero, div_zero]
  obtain ⟨hv, hden⟩ := aeltVal0_aeltOfB hmax ⟨pc.u, δp⟩ hδ
  refine ⟨?_, ?_⟩
  · rw [← aeval_rowAt0, ← phiC_alg R hC]
    exact (map_ne_zero_iff _ (phiC_injective R hC)).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (FF inp.C))).2 hden)
  · rw [← phiC_aeltVal0 R hC, hv, ← haE]
    exact (map_ne_zero_iff _ (phiC_injective R hC)).2 ha0

/-! ## A `Kᵢ` block -/

section RB

variable {inp : AlgInput} (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (ρ : Ck)
  (hρ : aeval ρ P.poly = 0)

/-- `eval_aeltOfK` for any numerator length, through `yval`. -/
lemma eval_aeltOfK_yval [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (R : AlgReal inp Ck L)
    (u : List (Poly (NF P))) (δ : Poly (NF P)) :
    R.eval ρ (aeltOfK u δ) = embRK (NF P) R (embAt P ρ hρ)
      (Risch.GC.K.yval (inp.C.baseChange (NF P)) u /
        algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P))) (CPolynomial.toPoly δ)) := by
  rw [map_div₀, Risch.GC.K.yval_eq_sum _ u u.length le_rfl, map_sum, AlgReal.eval, aeltOfK, kx_nfRow P ρ hρ,
    embRK_poly]
  congr 1
  rw [List.length_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < u.length := Finset.mem_range.1 hk
  rw [map_mul, map_pow, embRK_y, embRK_poly, List.getD_eq_getElem _ _ (by simpa using hk'),
    List.getElem_map, kx_nfRow P ρ hρ]
  congr 2
  rw [lget, List.getD_eq_getElem _ _ hk']

end RB

/-- `Kᵢ`'s modulus is the factor (monic). -/
lemma resFieldC_poly (C : Curve) (B : OrderBasis) (mc : MaxCert) (r : BElt) (i : ℕ)
    (h2 : 2 ≤ ((C6a.resFactorsC C B mc r).getD i 0).natDegree)
    (hm : (CPolynomial.toPoly ((C6a.resFactorsC C B mc r).getD i 0)).Monic) :
    (C6a.resFieldC C B mc r i).poly = CPolynomial.toPoly ((C6a.resFactorsC C B mc r).getD i 0) := by
  have hr : C6a.resFieldC C B mc r i = nfParams ((C6a.resFactorsC C B mc r).getD i 0) h2 := by
    unfold C6a.resFieldC; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]
  refine nfParams_poly _ h2 ?_
  rw [CPolynomial.leadingCoeff_toPoly]; exact hm

/-- **A `Kᵢ` block's log argument, generic in `P`**: for a `prinOfC` answer on a support with `SuppFacts` over
`K = NF P`, `aeltOfBK u δ` is nonzero at every root `ρ` of `P`'s modulus, with a nonzero denominator there, and has at
most `n` numerator rows (`prinOfC_sound`: the certified function is nonzero; `embRK` at `τ_ρ` is injective). -/
theorem blockK_ne {inp : AlgInput} (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W)
    {B : OrderBasis (NF P)} {mc : MaxCert (NF P)} {Bi Bs : OrderBasis (NF P)} {mcs : MaxCert (NF P)} {δ : List ℤ}
    {s : Risch.GC.K.WSuppK (NF P) W} (hs : Risch.GC.K.SuppFacts S (inp.C.baseChange (NF P)) B mc Bs mcs s)
    (m₁ : Mults) (pc : PCert (NF P)) (hpc : prinOfC (inp.C.baseChange (NF P)) B mc Bi δ s m₁ = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ P.poly = 0) :
    R.kx ρ (aeltOfBK inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)).den ≠ 0 ∧
      R.eval ρ (aeltOfBK inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)) ≠ 0 ∧
      (aeltOfBK inp.C.n B pc.u (piPow (s.fins.map (·.π)) pc.aexp)).num.length ≤ inp.C.n := by
  obtain ⟨D, E, -, -, hPr⟩ := prinOfC_sound S (inp.C.baseChange (NF P)) B mc Bi Bs mcs δ s hs m₁ pc hpc
  have ha0 := hPr.1
  have hmaxK := hs.fin
  have hδ : CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp) ≠ 0 := by
    intro h0
    apply ha0
    rw [Risch.GC.K.aElem, h0, map_zero, div_zero]
  have hD : CPolynomial.toPoly (denExcept B inp.C.n inp.C.n) ≠ 0 :=
    Risch.GC.K.toPoly_denAll_ne_zero hmaxK
  refine ⟨?_, ?_, ?_⟩
  · show R.kx ρ (nfRow _) ≠ 0
    rw [kx_nfRow P ρ hρ]
    refine eval₂_x_ne_zero _ R _ ?_
    rw [CPolynomial.toPoly_mul]
    exact mul_ne_zero hδ hD
  · show R.eval ρ (aeltOfK _ _) ≠ 0
    rw [eval_aeltOfK_yval P ρ hρ R]
    refine (map_ne_zero_iff _ (embRK (NF P) R (embAt P ρ hρ)).injective).2 ?_
    have hmul : Risch.GC.K.vecL B (inp.C.baseChange (NF P)) pc.u *
        algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
          (CPolynomial.toPoly (denExcept B inp.C.n inp.C.n)) =
        Risch.GC.K.yval (inp.C.baseChange (NF P)) (numPolyL B inp.C.n pc.u) :=
      Risch.GC.K.vecL_mul_den hmaxK pc.u
    have hinj := FaithfulSMul.algebraMap_injective (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
    have hD' : algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
        (CPolynomial.toPoly (denExcept B inp.C.n inp.C.n)) ≠ 0 := (map_ne_zero_iff _ hinj).2 hD
    have he : Risch.GC.K.yval (inp.C.baseChange (NF P)) (numPolyL B inp.C.n pc.u) /
        algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P)))
          (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp * denExcept B inp.C.n inp.C.n)) =
        Risch.GC.K.aElem (inp.C.baseChange (NF P)) B s pc := by
      rw [Risch.GC.K.aElem, ← hmul, CPolynomial.toPoly_mul, map_mul]
      field_simp
    rw [he]
    exact ha0
  · show ((numPolyL B inp.C.n pc.u).map nfRow).length ≤ inp.C.n
    rw [List.length_map]
    exact Risch.GC.K.length_numPolyL hmaxK pc.u

/-- `ρ` in `rootsZ` of a residue factor is a root of `Kᵢ`'s modulus. -/
lemma aeval_resFieldC {C : Curve} {B : OrderBasis} {mc : MaxCert} {r : BElt} {i : ℕ}
    (hi : i < (C6a.resFactorsC C B mc r).length) (h2 : 2 ≤ ((C6a.resFactorsC C B mc r).getD i 0).natDegree)
    {ρ : Ck} (hρ : ρ ∈ rootsZ Ck ((C6a.resFactorsC C B mc r).getD i 0)) :
    aeval ρ (C6a.resFieldC C B mc r i).poly = 0 := by
  have hmem : (C6a.resFactorsC C B mc r).getD i 0 ∈ C6a.resFactorsC C B mc r := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hmon := ((resFactorsC_spec C B mc r).2 _ hmem).1
  rw [resFieldC_poly C B mc r i h2 hmon, aeval_def]
  exact cval_of_mem_rootsZ (fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmon; exact Polynomial.not_monic_zero hmon) hρ

/-- `resDivCK`'s support, lifted, has `SuppFacts` over `Kᵢ` (`resDivCK_spec`, `liftSuppC_spec`). -/
theorem suppFacts_resDivCK {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (N : ℕ) :
    mDs.length = ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ∧
    ∃ Bs mcs, Risch.GC.K.SuppFacts (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i)).toIrrCert
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B) (MaxCert.bc mc) Bs mcs
      (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s N) := by
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s0, mDs', Bi', mci', hsome, -, -, hsF, hlen, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi h2
  rw [hsome] at hs
  cases hs
  exact ⟨hlen, _, _, (liftSuppC_spec _ _ _ hsF N).1⟩

/-- **In the final branch, one coordinate of a nonlinear factor**: the log argument `usOf[k]` meets the block
conditions at every root of `Rᵢ` and has at most `n` numerator rows. -/
theorem rbAt_entry {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : (rbAtC0 inp B mc Bi δ i).isNoOrder = false) (hnp : (rbAtC0 inp B mc Bi δ i).isNotPrin = false)
    (k : ℕ) (hk : k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : ρ ∈ rootsZ Ck ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) :
    R.kx ρ ((rbAtC0 inp B mc Bi δ i).usOf.getD k default).den ≠ 0 ∧
      R.eval ρ ((rbAtC0 inp B mc Bi δ i).usOf.getD k default) ≠ 0 ∧
      ((rbAtC0 inp B mc Bi δ i).usOf.getD k default).num.length ≤ inp.C.n := by
  unfold rbAtC0 at hno hnp ⊢
  dsimp only at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    haveI : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hρ' := aeval_resFieldC hi h2 hρ
    unfold rbFactorC0 at hno hnp ⊢
    dsimp only at hno hnp ⊢
    rcases hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with _ | ⟨m, s, mDs⟩
    · rw [hr] at hno; simp [RBOut.isNoOrder] at hno
    rw [hr] at hno hnp
    dsimp only at hno hnp ⊢
    split_ifs at hno hnp ⊢ with hdeg hall
    · simp [RBOut.isNotPrin] at hnp
    · simp only [RBOut.usOf]
      obtain ⟨hlenD, Bs, mcs, hsF⟩ := suppFacts_resDivCK hC hA hd i hi h2 hr
        (((mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)).map fun gd =>
          precNC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
            (OrderBasis.bc Bi) δ s gd.2).foldl max 0)
      have hkD : k < mDs.length := by rw [hlenD]; exact hk
      rw [List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map, List.getElem_map, List.getElem_map]
      have hsome := List.all_eq_true.1 hall _ (List.getElem_mem (by simpa using hkD))
      rw [List.getElem_map, List.getElem_map] at hsome
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc', hpc', rfl⟩ := Option.map_eq_some_iff.1 hpc
      rw [hpc]
      exact blockK_ne _ _ hsF _ pc' hpc' R ρ hρ'
    · simp [RBOut.isNotPrin] at hnp
  · exact absurd h2 (by omega)
  · simp [RBOut.isNoOrder] at hno

/-- A polynomial of degree at least `1` has a root in `Ck`. -/
lemma exists_mem_rootsZ {q : PQ} (h : 1 ≤ q.natDegree) : ∃ ρ : Ck, ρ ∈ rootsZ Ck q := by
  have hq : q ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at h; omega
  have hd : ((tp q).map (algebraMap ℚ Ck)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (Risch.Poly.toPoly_ne_zero hq),
      ← CPolynomial.natDegree_toPoly]
    exact_mod_cast (show q.natDegree ≠ 0 by omega)
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨ρ, (mem_rootsZ hq ρ).2 ?_⟩
  rwa [Polynomial.IsRoot, Polynomial.eval_map] at hρ

end Blocks

/-- **C6c-2-S10 `integrateMC0_holds`** (soundness of `integral`): an `integral` answer holds in every realization.
Its proof needs C6-3 (`deg` of a realization of an `SC` input) to read FF-level identities (S2, S5, `remBlocksP`'s
value) in `L`. `notElementary`'s soundness is C6c-6's (C6-6 and the R-B theory). -/
theorem integrateMC0_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC0 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  classical
  unfold integrateMC0 at h
  by_cases hv : inp.C.Valid = false
  · rw [ite_eq_left hv] at h; cases h
  rw [ite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [ite_eq_left hd] at h; cases h
  rw [ite_eq_right hd] at h
  have hshape : 2 ≤ inp.C.n ∧ inp.C.low.length = inp.C.n := by
    have hv' : inp.C.Valid = true := by simpa using hv
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
    exact hv'
  split at h
  swap
  · cases h
  rename_i B mc Bi mci δ hacc
  by_cases hg0 : (AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0) = true
  swap
  · rw [ite_eq_right hg0] at h; cases h
  rw [ite_eq_left hg0] at h
  have hA : AC.checkAccept inp.C B mc Bi mci δ = true := by
    simp only [Bool.and_eq_true] at hg0; exact hg0.1
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have hC : CHyp inp.C := chyp_of_accept hA hshape.1 hshape.2
  split_ifs at h with hz hr
  · -- zero residues: S2 in `L`
    obtain ⟨hb, hden, hval⟩ := rf_holds R hC hA hd a h
    refine ⟨fun b hb' => ?_, hden, fun b hb' => ?_, ?_⟩
    · rw [hb] at hb'; cases hb'
    · rw [hb] at hb'; cases hb'
    · rw [hb, List.map_nil, List.sum_nil, add_zero]; exact hval
  · -- all residues rational
    unfold ratBranchC0 at h
    rcases hrs : C4.resDivC inp.C B mc (remC inp B mc) with _ | ⟨m, s, Δ⟩
    · rw [hrs] at h; cases h
    rw [hrs] at h
    dsimp only at h
    split_ifs at h with hdeg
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
    unfold rbBranchC0 at h
    dsimp only at h
    rcases hp : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
    · rw [hp] at h; cases h
    rw [hp] at h
    dsimp only at h
    by_cases hno : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC0 inp B mc Bi δ)).any RBOut.isNoOrder
    · rw [ite_eq_left hno] at h; cases h
    rw [ite_eq_right hno] at h
    by_cases hnp : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC0 inp B mc Bi δ)).any RBOut.isNotPrin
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
        (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false := fun i hi => by
      have hm : rbAtC0 inp B mc Bi δ i ∈ (List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
          (rbAtC0 inp B mc Bi δ) := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      exact ⟨by simpa using hno _ hm, by simpa using hnp _ hm⟩
    have hspec := (resFactorsC_spec inp.C B mc (remC inp B mc)).2
    -- an entry of a block is a coordinate's log argument
    have hcu_of : ∀ b ∈ logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)
        (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)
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
      obtain ⟨h1, h2', -⟩ := rbAt_entry hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ
      exact ⟨h1, h2'⟩
    · obtain ⟨i, hi, h2, -, hcu'⟩ := hcu_of b hb
      obtain ⟨k, hk, hck⟩ := hcu' cu hcu
      rw [hck]
      obtain ⟨ρ, hρ⟩ := exists_mem_rootsZ (Ck := Ck) (le_trans (by norm_num) h2)
      exact (rbAt_entry hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ).2.2

end Risch.GC.C6c
