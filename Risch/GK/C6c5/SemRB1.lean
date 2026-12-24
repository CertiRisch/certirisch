import Risch.GK.C6c.SemMixedK
import Risch.GK.C6c5.RBK1Exits

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the root-block branch at genus ≥ 1, the residues

Ports over `K` (decisions (5)–(7), §28.53) of the old run's `Risch/GC/C6c5/RunOk.lean` (removed in ADR 0065 §28.59) (`rbFactorC1_ok`), `SoundTail.lean`
(`hu_coreC1`) and `SoundRB.lean` (removed in ADR 0065 §28.59) (`rbAtC1_NOf_ne`, `rbAtC1_mOf_ne`, `rbAt1_hu`, `rbTail1_residueFree`):

* `rbFactorC1K_ok`: an `ok m N gs us` answer comes from `resDivCK = some (m, s, mDs)`, has `N ≠ 0`, `gs` the scales,
  and each `us[idx]` is the log argument of a `prinOfC` answer on `N·(Δ_idx/g_idx)` over one lifted support;
* `rbAtC1K_NOf_ne`, `rbAtC1K_mOf_ne`;
* `hu_coreC1K`: a coordinate's log argument certified for `N·(Δ_{kj}/g_{kj})` has order
  `(m·N/g_{kj})·coordⱼ(coord_k(π_ρ(res g)))` (`hu_core_auxK` with `N`);
* `rbAt1_huK` (the run's outcome), **`rbTail1_residueFreeK`** (S12 for `rbBranchC1K`).

Internal, unsigned.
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

/-- **The shape of an `ok` answer of `rbFactorC1K`.** -/
theorem rbFactorC1K_ok {inp : AlgInputK K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)] {m N : ℕ} {gs : List ℕ} {us : List (AEltK K)}
    (hok : rbFactorC1K inp B mc Bi mci δ hA hn hl hd i w h = .ok m N gs us) :
    ∃ s mDs, Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs) ∧ N ≠ 0 ∧
      gs = mDs.map scaleOf ∧ us.length = mDs.length ∧ ∃ Nl : ℕ, ∀ idx, idx < mDs.length → ∃ pc,
        prinOfC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (CM.mapB (Risch.GK.M2.presHom _ w h) B)
          (CM.mapMC (Risch.GK.M2.presHom _ w h) mc) (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) δ
          (liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s Nl)
          (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf (mDs.getD idx default)) (mDs.getD idx default)))
          = some pc ∧
        us.getD idx default = aeltOfBKK (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
          w inp.C.n (CM.mapB (Risch.GK.M2.presHom _ w h) B) pc.u
          (piPow ((liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s Nl).fins.map (·.π)) pc.aexp) := by
  unfold rbFactorC1K at hok
  dsimp only at hok
  split at hok
  · cases hok
  rename_i m0 s mDs hr
  split at hok
  · cases hok
  rename_i hds
  split at hok
  · cases hok
  rename_i Bs mcs hf
  split at hok
  swap
  · cases hok
  rename_i hall
  split at hok
  swap
  · cases hok
  rename_i hus
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Risch.GK.M2.RBOut.ok.inj hok
  refine ⟨s, mDs, hr, ?_, by simp [List.map_map, Function.comp_def], by simp, ?_⟩
  · have := (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (mapC_shape (Risch.GK.M2.presHom _ w h) hn hl).1
      (mapC_shape (Risch.GK.M2.presHom _ w h) hn hl).2 (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)).hw
    have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
    have : Fact (Irreducible (CM.mapC (baseSearchK (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C)
      (mapC_shape (Risch.GK.M2.presHom _ w h) hn hl).1 (mapC_shape (Risch.GK.M2.presHom _ w h) hn hl).2
      (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)).ι (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C)).toPolyK) :=
      ⟨irr_mapC_of_acceptK _ (checkAccept_runK (Risch.GK.M2.presHom _ w h) hA)⟩
    refine Nat.pos_iff_ne_zero.1 (Risch.GC.C6c.D5.foldl_lcm_pos _ 1 one_pos fun x hx => ?_)
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall o ho)
    obtain ⟨gd, -, hgd⟩ := List.mem_map.1 ho
    rw [hn', Option.getD_some]
    rw [hn'] at hgd
    have := (Risch.GC.C6c.D5.ordAtC_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hgd).1
    omega
  · exact ⟨_, fun k hk => by
      have hsome := List.all_eq_true.1 hus _ (List.getElem_mem (by simpa using hk))
      rw [List.getElem_map] at hsome
      obtain ⟨pc0, hpc0⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨pc, hpc, hpcu⟩ := Option.map_eq_some_iff.1 hpc0
      simp only [List.getElem_map] at hpc
      rw [List.getD_eq_getElem _ _ hk]
      refine ⟨pc, hpc, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
      simp only [List.getElem_map, hpc, Option.map_some, Option.getD_some]⟩

/-- `NOf` of `rbAtC1K` is never `0`. -/
lemma rbAtC1K_NOf_ne {inp : AlgInputK K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) :
    (rbAtC1K inp B mc Bi mci δ hA hn hl hd i).NOf ≠ 0 := by
  unfold rbAtC1K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    generalize ho : rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2 = o
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨-, -, -, hN, -⟩ := rbFactorC1K_ok hA hn hl hd i _ hc.2 ho
      exact hN
    · simp [Risch.GK.M2.RBOut.NOf]
    · simp [Risch.GK.M2.RBOut.NOf]
  all_goals simp [Risch.GK.M2.RBOut.NOf]

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `mOf` of `rbAtC1K` is never `0`. -/
lemma rbAtC1K_mOf_ne {inp : AlgInputK K} [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) : (rbAtC1K inp B mc Bi mci δ hA hn hl hd i).mOf ≠ 0 := by
  unfold rbAtC1K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
    have hB := checkMax_of_acceptK hA
    have hg : (gC inp B mc).d ≠ 0 := hd
    obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
    obtain ⟨m', s', mDs', Bi', mci', hsome, -, hm1, -⟩ :=
      resDivCK_specK inp.C B mc hB hC.hn hC.hl (remC inp B mc) hR hVm i _ hc.2
    generalize ho : rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2 = o
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -⟩ := rbFactorC1K_ok hA hn hl hd i _ hc.2 ho
      rw [hsome] at hr
      cases hr
      simp only [Risch.GK.M2.RBOut.mOf]
      omega
    · simp [Risch.GK.M2.RBOut.mOf]
    · simp [Risch.GK.M2.RBOut.mOf]
  all_goals simp [Risch.GK.M2.RBOut.mOf]

section Hu

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **`hu_coreCK` with `N`** (`hu_coreC1` over `K`; removed in ADR 0065 §28.59): a log argument certified for `N·(Δ_{kj}/g_{kj})` has order
`(m·N/g_{kj})·coordⱼ(coord_k(π_ρ(res g)))`. -/
theorem hu_coreC1K [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (Nl N : ℕ) (pc : PCert (NF (presField w)))
    (hpc : prinOfC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (CM.mapB (Risch.GK.M2.presHom _ w h) B)
      (CM.mapMC (Risch.GK.M2.presHom _ w h) mc) (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) δ
      (liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s Nl)
      (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default))) = some pc)
    (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) (p : DPlace Ck L) :
    ((scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfBKK (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
          w inp.C.n (CM.mapB (Risch.GK.M2.presHom _ w h) B) pc.u
          (piPow ((liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s Nl).fins.map (·.π)) pc.aexp)))).order : ℚ) =
      (m : ℚ) * (N : ℕ) * coordLin j (Risch.GK.M2.coordAtK (K := K)
        ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ
        (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k) := by
  classical
  have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
      Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmonπ, hirrπ⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirrπ⟩
  have hπ0 : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmonπ; exact Polynomial.not_monic_zero hmonπ
  have hρ' := Risch.GK.M2.cval_of_mem_rootsZ hπ0 hρ
  obtain ⟨Bs, mcs, hf, -⟩ := Risch.GK.C4.inf_setting (C := inp.C) hC.hn hC.hl
  have hsF := suppFacts_runK hA hC.hn hC.hl hd i w h hs hf
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec _ _ s hsF Nl
  obtain ⟨D, E, hD, hE, hPr⟩ := prinOfC_sound _ _ _ _ _ _ _ δ _ hs' _ pc hpc
  rw [eval_aeltOfBKK_aElem R _ w h ρ hρ' _ hs' pc]
  exact hu_core_auxK hC R _ w h hmonπ ρ hρ hρ' _ k j N
    (fun τ hτ p Q e hpQ => (resDivCK_resK hC hA hd i hi w h hs R τ hτ p Q e hpQ).2 k hk j) _ hPr.1
    (fun Q => by
      rw [hPr.2 Q, congrFun hE Q, Risch.GC.C6c.wdivFun_zeroOnK, congrFun hD Q, hw,
        Risch.GC.C6c.D5.smul_eq_scaleM, Risch.GC.K.wdivFun_scaleM]
      simp) p

/-- **`rbAt1_hu` over `K`** (removed in ADR 0065 §28.59): each coordinate's log argument of `rbAtC1K`'s outcome has order
`(mOf·NOf/g_{kj})·coordⱼ(coord_k(π_ρ(res g)))`. -/
theorem rbAt1_huK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (hno : rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder)
    (hnp : rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (R : AlgRealK inp Ck L) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) (p : DPlace Ck L) :
    (((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).gsOf.getD (Risch.GK.C6a.crdIdx k j) 1 : ℕ) : ℚ) *
        ((p.φ (R.eval ρ ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).usOf.getD (Risch.GK.C6a.crdIdx k j)
          default))).order : ℚ) =
      ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).mOf : ℚ) * ((rbAtC1K inp B mc Bi mci δ hA hn hl hd i).NOf : ℚ) *
        coordLin j (Risch.GK.M2.coordAtK (K := K)
          ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree ρ
          (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k) := by
  unfold rbAtC1K at hno hnp ⊢
  dsimp only at hno hnp ⊢
  split_ifs at hno hnp ⊢ with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
    generalize ho : rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2 = o at hno hnp ⊢
    rcases o with ⟨m, N, gs, us⟩ | _ | _
    · obtain ⟨s, mDs, hr, -, rfl, -, Nl, hpc⟩ := rbFactorC1K_ok hA hn hl hd i _ hc.2 ho
      have hlenD := resDivCK_length inp.C B mc (remC inp B mc) i _ hc.2 hr
      have hkD : Risch.GK.C6a.crdIdx k j < mDs.length := by
        rw [hlenD]; unfold Risch.GK.C6a.crdIdx; have := j.2; nlinarith
      obtain ⟨pc, hpc, hu⟩ := hpc _ hkD
      simp only [Risch.GK.M2.RBOut.usOf, Risch.GK.M2.RBOut.gsOf, Risch.GK.M2.RBOut.mOf,
        Risch.GK.M2.RBOut.NOf]
      rw [hu, List.getD_eq_getElem _ _ (by simpa using hkD), List.getElem_map,
        ← List.getD_eq_getElem _ default hkD]
      exact hu_coreC1K hC hA hd i hi _ hc.2 hr k hk j Nl N pc hpc R ρ hρ p
    · exact absurd rfl hno
    · exact absurd rfl hnp
  · exact absurd h2 (by omega)
  · exact absurd rfl hno

/-- **S12 for `rbBranchC1K`** (`rbTail1_residueFree` over `K`; removed in ADR 0065 §28.59): in the final branch, with a nonlinear factor, `g`
minus the log blocks has zero residue at every `DPlace`. -/
theorem rbTail1_residueFreeK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) {cs : List (List (Poly K))}
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .noOrder ∧ rbAtC1K inp B mc Bi mci δ hA hn hl hd i ≠ .notPrin)
    (R : AlgRealK inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.mOf)
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.NOf)
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.gsOf)
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map Risch.GK.M2.RBOut.usOf)).map (blockValK R)).sum) = 0 := by
  classical
  obtain ⟨hnd, hmi⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs', hcs', hchk⟩ := Risch.GK.M2.psiOf_spec _ hnd hmi
  rw [hcs] at hcs'
  cases hcs'
  have hget : ∀ {β : Type} (f : Risch.GK.M2.RBOut K → β) (d : β) (i : ℕ),
      i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map f).getD i d = f (rbAtC1K inp B mc Bi mci δ hA hn hl hd i) :=
    fun f d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa [outsK1] using hi), List.getElem_map]
      unfold outsK1
      rw [List.getElem_map, List.getElem_range]
  have hout' : ∀ {β : Type} (f : Risch.GK.M2.RBOut K → β) (d : β) (i : ℕ),
      ¬ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      ((outsK1 inp B mc Bi mci δ hA hn hl hd).map f).getD i d = d := fun f d i hi => by
    rw [List.getD_eq_default _ _ (by simp [outsK1]; omega)]
  refine logBlocks_resK _ hmi cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) R p
    (fun i hi h2 k hk j ρ hρ => ?_) (res_span_CK hC hA hd hnl R p)
  · by_cases hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC1K_mOf_ne hC hA hn hl hd i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · by_cases hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC1K_NOf_ne hA hn hl hd i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi]
    exact rbAt1_huK hC hA hn hl hd i hi h2 (hout i hi).1 (hout i hi).2 k hk j R ρ hρ p

end Hu

end Risch.GK.C6c
