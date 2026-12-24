import Risch.GK.C6c5.SemRB1

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the root-block branch at genus ≥ 1 is sound

Ports over `K` of the old run's `Risch/GC/C6c5/SoundRB.lean` (removed in ADR 0065 §28.59)'s `rbAt1_ne_notPrin`, `Holds.lean` (removed in ADR 0065 §28.59)'s `rbAt1_entry` and the root-block
parts of `integrateMC1_holds`/`integrateMC1_sound` (removed in ADR 0065 §28.59), then the genus ≥ 1 dispatch:

* `rbAt1_ne_notPrinK` (E5 with `N`): under an elementary integral no factor is `notPrin` (the degree gate,
  `rbGateKK`; the torsion exit: `torsion_of_elementary_CKK_of` with S2 over `Kᵢ` (`resDivCK_resK`), `tor_of_scale`,
  and the generic `prinOfC_mul_isSome` at the run's base point over `Kᵢ`);
* `rbAt1_entryK`, `rbBlocks_condsK1`: the blocks meet the block conditions;
* **`rbBranchC1K_sound`**, **`rbBranchC1K_holds`** (no `[Differential K]`/`Fact` binders; `hone` from `absIrrDecide`);
* **`logBranchC1K_sound`**, **`logBranchC1K_holds`**: zero residues ↦ `residueFreeC`; all residues in `K` ↦
  `ratBranchC1K_sound` at the search's base point (`baseSearchK`); otherwise ↦ `rbBranchC1K` (`hnl_of_resRatK`).

No genus hypothesis is needed: the torsion exit goes through `ordAtC` at any genus. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GCInt (DPlace)
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound)
open Risch.AlgC.M2 (scaleOf divMults degWK)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

attribute [local instance] instInhabitedAEltK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

local instance instFactMonicSRB1b (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

section NotPrin

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **E5 with `N` over `K`: under an elementary integral no factor of `rbBranchC1K` is `notPrin`.** -/
theorem rbAt1_ne_notPrinK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (R : AlgRealK inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin := by
  unfold rbAtC1K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
    have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
        Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨hmonπ, hirrπ⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
    have : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirrπ⟩
    obtain ⟨Bs0, mcs0, hf0, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hC.hn hC.hl
    intro ho
    unfold rbFactorC1K at ho
    dsimp only at ho
    split at ho
    · cases ho
    rename_i m0 s mDs hr
    have hlen := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
    have hcrd : ∀ Δ ∈ mDs, ∃ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree,
        ∃ j : Fin (ClassCBase.d K), Δ = mDs.getD (Risch.GK.C6a.crdIdx k j) default := by
      intro Δ hΔ
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hΔ
      obtain ⟨k, hk, j, hkj⟩ := exists_crdIdx (hlen ▸ hidx)
      exact ⟨k, hk, j, by rw [hkj, List.getD_eq_getElem _ _ hidx]⟩
    split at ho
    · rename_i hds
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 hds
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, j, rfl⟩ := hcrd Δ hΔ
      have h0 := rbGateKK R hC hA hd i hi _ hc.2 hr hf0 k hk j hel
      dsimp only at hne
      rw [h0] at hne
      simp at hne
    rename_i hds
    split at ho
    · cases ho
    rename_i Bs mcs hf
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
    obtain ⟨k, hk, j, hkj⟩ := hcrd Δ hΔ
    obtain ⟨Nk, hNk⟩ := Option.isSome_iff_exists.1
      (List.all_eq_true.1 hall _ (List.mem_map_of_mem (List.mem_map_of_mem hΔ)))
    dsimp only at hNk
    rw [Option.isSome_map]
    have hsF := suppFacts_runK hA hn hl hd i _ hc.2 hr hf
    have hcmΔ := resDivCK_checkMults inp.C B mc (remC inp B mc) i _ hc.2 hr Δ hΔ
    have hm₁ := Risch.AlgC.M2.checkMults_divMults s Δ (scaleOf Δ) hcmΔ
    obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hm₁
    obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hcmΔ
    have hDs : ⇑(scaleOf Δ • D₁) = ⇑D := by
      funext Q
      rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, congrFun hD Q]
      conv_rhs => rw [← Risch.AlgC.M2.scaleM_divMults Δ]
      exact (Risch.GC.K.wdivFun_scaleM _ _ _ _ Q).symm
    have htorD := torsion_of_elementary_CKK_of R hC hA _ _ hc.2 hmonπ k j hel
      (fun τ hτ p Q e hpQ => by
        rw [hkj]; exact (resDivCK_resK hC hA hd i hi _ hc.2 hr R τ hτ p Q e hpQ).2 k hk j)
      (fun τ hτ p Q e hpQ => (resDivCK_resK hC hA hd i hi _ hc.2 hr R τ hτ p Q e hpQ).1) D hD
    rw [← DFunLike.coe_injective hDs] at htorD
    have htor := Risch.GC.C6c.D5.tor_of_scale D₁ _ (Risch.AlgC.M2.scaleOf_pos Δ) htorD
    have hone' : (CM.mapMC (Risch.GK.M2.presHom _ _ hc.2) mc).one.length ≤
        (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).n := by
      simp only [CM.mapMC, List.length_map]; exact hone
    have := (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C)
      (mapC_shape (Risch.GK.M2.presHom _ _ hc.2) hn hl).1 (mapC_shape (Risch.GK.M2.presHom _ _ hc.2) hn hl).2
      (checkAccept_runK (Risch.GK.M2.presHom _ _ hc.2) hA)).hw
    have : Fact (Irreducible (CM.mapC (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C)
      (mapC_shape (Risch.GK.M2.presHom _ _ hc.2) hn hl).1 (mapC_shape (Risch.GK.M2.presHom _ _ hc.2) hn hl).2
      (checkAccept_runK (Risch.GK.M2.presHom _ _ hc.2) hA)).ι (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C)).toPolyK) :=
      ⟨irr_mapC_of_acceptK _ (checkAccept_runK (Risch.GK.M2.presHom _ _ hc.2) hA)⟩
    refine Risch.GC.C6c.D5.prinOfC_mul_isSome NF.isAlgebraic _ _ _ _ (mapC_shape _ hn hl).1
      (mapC_shape _ hn hl).2 (checkAccept_runK _ hA) hone' s hsF _ _ _ _ _ hm₁ ⟨D₁, hD₁, htor⟩ Nk _ hNk
      (Risch.GC.C6c.D5.dvd_foldl_lcm _ _ _ (Or.inl (List.mem_map.2 ⟨_, List.mem_map_of_mem
        (List.mem_map_of_mem hΔ), by rw [hNk]; rfl⟩))) _ ?_
    apply le_foldl_maxK
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨Δ, hΔ, rfl⟩, rfl⟩
  · simp
  · simp

end NotPrin

section Entry

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **In the final branch, one coordinate of a nonlinear factor at genus ≥ 1** (`rbAt1_entry` over `K`; removed in ADR 0065 §28.59). -/
theorem rbAt1_entryK [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder)
    (hnp : rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin) (idx : ℕ)
    (hidx : idx < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree * ClassCBase.d K)
    (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) :
    R.kx ρ ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).usOf.getD idx default).den ≠ 0 ∧
      R.eval ρ ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).usOf.getD idx default) ≠ 0 ∧
      ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).usOf.getD idx default).num.length ≤ inp.C.n := by
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) with hRs
  have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp (Rs.getD i 0))) := ⟨hirr⟩
  have hR0 : Rs.getD i 0 ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmon; exact Polynomial.not_monic_zero hmon
  have hρ' : (tp (Rs.getD i 0)).eval₂ (algebraMap K Ck) ρ = 0 := Risch.GK.M2.cval_of_mem_rootsZ hR0 hρ
  unfold rbAtC1K at hno hnp ⊢
  dsimp only at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) :=
      ⟨irr_mapC_of_acceptK _ hA⟩
    generalize ho : rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2 = o at hno hnp ⊢
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -, -, -, Nl, hpc⟩ := rbFactorC1K_ok hA hn hl hd i _ hc.2 ho
      have hlenD := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
      obtain ⟨pc, hpc, hu⟩ := hpc idx (by rw [hlenD]; exact hidx)
      obtain ⟨Bs, mcs, hf, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hn hl
      have hsF := suppFacts_runK hA hn hl hd i _ hc.2 hr hf
      simp only [Risch.GK.M2.RBOut.usOf]
      rw [hu]
      exact blockKK_ne R _ _ hc.2 ρ hρ' _ (liftSuppC_spec _ _ s hsF _).1 _ pc hpc
    · exact absurd rfl hno
    · exact absurd rfl hnp
  · rw [← hRs] at hlin; omega
  · exact absurd rfl hno

/-- **The blocks meet the block conditions** at genus ≥ 1 (`rbAt1_entryK`). -/
lemma rbBlocks_condsK1 [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (cs : List (List (Poly K)))
    (hout : ∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder ∧ rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin)
    (R : AlgRealK inp Ck L) :
    (∀ b ∈ logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.mOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.NOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.gsOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.usOf),
      ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    (∀ b ∈ logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.mOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.NOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.gsOf)
        ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.usOf),
      ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) := by
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) with hRs
  have hlen : (outsK1 inp B mc Bi mci δ hA hn hl hd).length = Rs.length := by
    unfold outsK1; rw [List.length_map, List.length_range]
  have hgetD : ∀ i < Rs.length, (outsK1 inp B mc Bi mci δ hA hn hl hd).getD i default =
      rbAtC1K inp B mc Bi mci δ hA hn hl hd i := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    unfold outsK1; rw [List.getElem_map, List.getElem_range]
  refine ⟨fun b hb ρ hρ cu hcu => ?_, fun b hb cu hcu => ?_⟩
  · obtain ⟨i, hi, h2, hb1, hcu'⟩ := mem_logBlocksC0K hlen hb
    obtain ⟨idx, hidx, hck⟩ := hcu' cu hcu
    rw [hb1] at hρ
    rw [hck, hgetD i hi]
    obtain ⟨h1, h2', -⟩ := rbAt1_entryK hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ
    exact ⟨h1, h2'⟩
  · obtain ⟨i, hi, h2, -, hcu'⟩ := mem_logBlocksC0K hlen hb
    obtain ⟨idx, hidx, hck⟩ := hcu' cu hcu
    rw [hck, hgetD i hi]
    have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hmon := ((resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem).1
    have hR0 : Rs.getD i 0 ≠ 0 := fun h0 => by
      rw [h0, CPolynomial.toPoly_zero] at hmon; exact Polynomial.not_monic_zero hmon
    have hdeg : ((tp (Rs.getD i 0)).map (algebraMap K Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (Risch.Poly.toPoly_ne_zero hR0),
        ← CPolynomial.natDegree_toPoly]
      exact_mod_cast (show (Rs.getD i 0).natDegree ≠ 0 by omega)
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    have hρ' : ρ ∈ rootsZK Ck (Rs.getD i 0) := by
      rw [Risch.GK.M2.mem_rootsZK hR0, ← Polynomial.eval_map]; exact hρ
    exact (rbAt1_entryK hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ').2.2

end Entry

section Sound

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **`rbBranchC1K` is sound** (with the derivation of `K` as a section variable; see `rbBranchC1K_holds`). -/
theorem rbBranchC1K_sound (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (R : AlgRealK inp Ck L) : (rbBranchC1K inp B mc Bi mci δ hA hn hl hd).Holds R := by
  classical
  rcases hres : rbBranchC1K inp B mc Bi mci δ hA hn hl hd with a | _ | why
  · obtain ⟨lb, hcore, hfin⟩ := rbBranchC1K_integral inp B mc Bi mci δ hA hn hl hd a hres
    obtain ⟨cs, -, hout, rfl⟩ := rbCoreC1K_blocks inp B mc Bi mci δ hA hn hl hd lb hcore
    unfold finishC at hfin
    split at hfin
    swap
    · cases hfin
    swap
    · cases hfin
    rename_i a' ha'
    cases hfin
    obtain ⟨hblk, hlen⟩ := rbBlocks_condsK1 hA hn hl hd cs hout R
    refine tail_holdsK hC hA hd _ (fun b hb => ?_) R hblk hlen a' ha'
    have hlen' : (outsK1 inp B mc Bi mci δ hA hn hl hd).length =
        (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length := by
      unfold outsK1; rw [List.length_map, List.length_range]
    obtain ⟨i, hi, -, hb1, -⟩ := mem_logBlocksC0K hlen' hb
    rw [hb1]
    have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
        Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  · show ¬ HasElementaryIntegralAnyConstants L R.gVal
    intro hel
    rcases rbBranchC1K_notElementary inp B mc Bi mci δ hA hn hl hd hres with hne | ⟨lb, hcore, hfin⟩
    · obtain ⟨i, hi, hnp⟩ := rbCoreC1K_notElem inp B mc Bi mci δ hA hn hl hd hne
      exact rbAt1_ne_notPrinK hC hA hone hn hl hd i hi R hel hnp
    · obtain ⟨cs, hcs, hout, rfl⟩ := rbCoreC1K_blocks inp B mc Bi mci δ hA hn hl hd lb hcore
      have hrf : residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp
          (logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
            ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.mOf)
            ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.NOf)
            ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.gsOf)
            ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.usOf))))) B mc δ =
            .notElementary := by
        unfold finishC at hfin
        split at hfin <;> first | assumption | cases hfin
      obtain ⟨hblk, hlen⟩ := rbBlocks_condsK1 hA hn hl hd cs hout R
      exact tail_notElemK hC hA hd _ R hblk hlen (rbTail1_residueFreeK hC hA hn hl hd hnl hcs hout R) hrf hel
  · trivial

/-- **The genus ≥ 1 dispatch is sound** (with the derivation of `K` as a section variable; see
`logBranchC1K_holds`). -/
theorem logBranchC1K_sound (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (R : AlgRealK inp Ck L) :
    (logBranchC1K inp B mc Bi mci δ hA hn hl hd).Holds R := by
  unfold logBranchC1K
  split_ifs with hz hr
  · rcases hres : residueFreeC inp B mc δ with a | _ | why
    · exact residueFreeC_holdsK R hC hA hd a hres
    · exact notElem_of_rfK hC hA hd hres R (residueFree_of_resZeroCK R hC hA hd hz)
    · trivial
  · have := (baseSearchK inp.C hn hl hA).hw
    have := (baseSearchK_spec inp.C hn hl hA).2
    exact ratBranchC1K_sound inp hC hA hone hd hr _ _ _ _ R
  · have hB := checkMax_of_acceptK hA
    have hg' : (gC inp B mc).d ≠ 0 := hd
    obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg'
    exact rbBranchC1K_sound inp hC hA hone hn hl hd
      (hnl_of_resRatK hC.hn hC.hl hB hR hVm (by simpa using hr)) R

end Sound

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **`rbBranchC1K` is sound** (C6c-5-S2's root-block part over `K`; internal, unsigned): on a curve that
`absIrrDecide` accepts with these certificates and `checkAccept` passes, of valid shape, with a nonzero denominator
and a residue factor nonlinear over `K`, every answer of `rbBranchC1K` holds in every realization whose constants fix
`K`. -/
theorem rbBranchC1K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L]
    [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (rbBranchC1K inp B mc Bi mci δ hA hn hl hd).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact rbBranchC1K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hn hl hd hnl R

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **The genus ≥ 1 dispatch over `K` is sound** (internal, unsigned): on a curve that `absIrrDecide` accepts with
these certificates and `checkAccept` passes, of valid shape, with a nonzero denominator, every answer of
`logBranchC1K` holds in every realization whose constants fix `K`. -/
theorem logBranchC1K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L]
    [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (logBranchC1K inp B mc Bi mci δ hA hn hl hd).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact logBranchC1K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hn hl hd R

end Risch.GK.C6c
