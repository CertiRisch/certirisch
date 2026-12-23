import Risch.GK.C6c.SemRBTail3
import Risch.GK.C6c.SemSound

/-!
# ADR 0065 GK group 5 (over a constant field `K`): S12 over `K` and the soundness of `rbBranchC0K`

Port of `Risch/GC/C6c/SemTail4.lean` (`rbAtC0_NOf_ne`, `rbAtC0_mOf_ne`, S12 `rbTail_residueFree`) and the root-block
part of `Risch/GC/C6c/SemSound5.lean`'s `integrateMC0_sound` over `K`:

* `rbAtC0K_NOf_ne`, `rbAtC0K_mOf_ne`: the outcome's scales are never `0`;
* **`rbTail_residueFreeK`** (S12 over `K`): in `rbBranchC0K`'s final branch (`psiOf` answered, no factor `noOrder` or
  `notPrin`), with a nonlinear factor, `g` minus the log blocks has zero residue at every `DPlace` (`logBlocks_resK`
  with `psiOf_spec`, `rbAt_huK` and `res_span_CK`);
* `rbBlocks_condsK`: the blocks meet the block conditions in every realization (`rbAt_entryK`);
* **`rbBranchC0K_sound`**: every answer of `rbBranchC0K` holds (with the derivation of `K` as a section variable):
  `integral` by `rbBranchC0K_holds_integral`; `notElementary` from a factor's `notPrin` (`rbAt_ne_notPrinK`, which
  takes `hone`) or from the tail (`tail_notElemK` with S12); `refused` trivially;
* **`rbBranchC0K_holds`**: the same without the `[Differential K]`/`Fact` binders (the zero derivation), `hone`
  discharged from the run's `absIrrDecide` answer (`absIrrDecide_one_length`).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GCInt (DPlace)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

attribute [local instance] instInhabitedAEltK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- `NOf` of the run's outcome is never `0` (`N = 1` at genus 0). -/
lemma rbAtC0K_NOf_ne (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)
    (r : BElt K) (i : ℕ) : (rbAtC0K inp B mc Bi δ r i).NOf ≠ 0 := by
  unfold rbAtC0K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    unfold rbFactorC0K
    dsimp only
    rcases Risch.GK.C6a.resDivCK inp.C B mc r i _ hc.2 with _ | ⟨m, s, mDs⟩
    · simp [Risch.GK.M2.RBOut.NOf]
    · dsimp only
      split_ifs <;> simp [Risch.GK.M2.RBOut.NOf]
  · simp [Risch.GK.M2.RBOut.NOf]
  · simp [Risch.GK.M2.RBOut.NOf]

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `mOf` of the run's outcome is never `0` (`resDivCK`'s scale is `≥ 1`). -/
lemma rbAtC0K_mOf_ne {inp : AlgInputK K} [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (i : ℕ) :
    (rbAtC0K inp B mc Bi δ (remC inp B mc) i).mOf ≠ 0 := by
  unfold rbAtC0K
  dsimp only
  split_ifs with hc hlin
  · have := Risch.GK.M2.fact_presField _ _ hc.2
    have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ hc.2) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
    have hB := checkMax_of_acceptK hA
    have hg : (gC inp B mc).d ≠ 0 := hd
    obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
    obtain ⟨m', s', mDs', Bi', mci', hsome, -, hm1, -⟩ :=
      resDivCK_specK inp.C B mc hB hC.hn hC.hl (remC inp B mc) hR hVm i _ hc.2
    unfold rbFactorC0K
    dsimp only
    rw [hsome]
    dsimp only
    split_ifs <;> simp [Risch.GK.M2.RBOut.mOf]; omega
  · simp [Risch.GK.M2.RBOut.mOf]
  · simp [Risch.GK.M2.RBOut.mOf]

section Tail

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **S12 over `K` (`rbTail_residueFreeK`).** In `rbBranchC0K`'s final branch, with a nonlinear factor, `g` minus the
log blocks has zero residue at every `DPlace`. -/
theorem rbTail_residueFreeK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) {cs : List (List (Poly K))}
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .noOrder ∧ rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .notPrin)
    (R : AlgRealK inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.mOf)
      ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.NOf)
      ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.gsOf)
      ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.usOf)).map (blockValK R)).sum) = 0 := by
  classical
  obtain ⟨hnd, hmi⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs', hcs', hchk⟩ := Risch.GK.M2.psiOf_spec _ hnd hmi
  rw [hcs] at hcs'
  cases hcs'
  have hget : ∀ {β : Type} (f : Risch.GK.M2.RBOut K → β) (d : β) (i : ℕ),
      i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      ((outsK inp B mc Bi δ (remC inp B mc)).map f).getD i d = f (rbAtC0K inp B mc Bi δ (remC inp B mc) i) :=
    fun f d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa [outsK] using hi), List.getElem_map]
      unfold outsK
      rw [List.getElem_map, List.getElem_range]
  have hout' : ∀ {β : Type} (f : Risch.GK.M2.RBOut K → β) (d : β) (i : ℕ),
      ¬ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      ((outsK inp B mc Bi δ (remC inp B mc)).map f).getD i d = d := fun f d i hi => by
    rw [List.getD_eq_default _ _ (by simp [outsK]; omega)]
  refine logBlocks_resK _ hmi cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) R p
    (fun i hi h2 k hk j ρ hρ => ?_) (res_span_CK hC hA hd hnl R p)
  · by_cases hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC0K_mOf_ne hC hA hd i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · by_cases hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC0K_NOf_ne inp B mc Bi δ (remC inp B mc) i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi]
    exact rbAt_huK hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk j R ρ hρ p

/-- **The blocks meet the block conditions** in every realization (`rbAt_entryK`). -/
lemma rbBlocks_condsK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (cs : List (List (Poly K)))
    (hout : ∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .noOrder ∧ rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .notPrin)
    (R : AlgRealK inp Ck L) :
    (∀ b ∈ logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.mOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.NOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.gsOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.usOf),
      ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    (∀ b ∈ logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.mOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.NOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.gsOf)
        ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.usOf),
      ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) := by
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) with hRs
  have hlen : (outsK inp B mc Bi δ (remC inp B mc)).length = Rs.length := by
    unfold outsK; rw [List.length_map, List.length_range]
  have hgetD : ∀ i < Rs.length, (outsK inp B mc Bi δ (remC inp B mc)).getD i default =
      rbAtC0K inp B mc Bi δ (remC inp B mc) i := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    unfold outsK; rw [List.getElem_map, List.getElem_range]
  refine ⟨fun b hb ρ hρ cu hcu => ?_, fun b hb cu hcu => ?_⟩
  · obtain ⟨i, hi, h2, hb1, hcu'⟩ := mem_logBlocksC0K hlen hb
    obtain ⟨idx, hidx, hck⟩ := hcu' cu hcu
    rw [hb1] at hρ
    rw [hck, hgetD i hi]
    obtain ⟨h1, h2', -⟩ := rbAt_entryK hA hC.hn hC.hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ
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
    exact (rbAt_entryK hA hC.hn hC.hl hd i hi h2 (hout i hi).1 (hout i hi).2 idx hidx R ρ hρ').2.2

end Tail

section Sound

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **`rbBranchC0K` is sound** (with the derivation of `K` as a section variable; see `rbBranchC0K_holds`). -/
theorem rbBranchC0K_sound (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hg : C5c.genusC δ = 0)
    (hd : inp.den ≠ 0) (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (R : AlgRealK inp Ck L) : (rbBranchC0K inp B mc Bi δ).Holds R := by
  classical
  rcases hres : rbBranchC0K inp B mc Bi δ with a | _ | why
  · exact rbBranchC0K_holds_integral hC hA hd R a hres
  · show ¬ HasElementaryIntegralAnyConstants L R.gVal
    intro hel
    rcases rbBranchC0K_notElementary inp B mc Bi δ hres with hne | ⟨lb, hcore, hfin⟩
    · obtain ⟨i, hi, hnp⟩ := rbCoreC0K_notElem inp B mc Bi δ (remC inp B mc) hne
      have h := rbAt_ne_notPrinK hC hA hone hg hd i hi R hel
      rw [hnp] at h
      cases h
    · obtain ⟨cs, hcs, hout, rfl⟩ := rbCoreC0K_blocks inp B mc Bi δ (remC inp B mc) lb hcore
      have hrf : residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp
          (logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
            ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.mOf)
            ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.NOf)
            ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.gsOf)
            ((outsK inp B mc Bi δ (remC inp B mc)).map Risch.GK.M2.RBOut.usOf))))) B mc δ = .notElementary := by
        unfold finishC at hfin
        split at hfin <;> first | assumption | cases hfin
      obtain ⟨hblk, hlen⟩ := rbBlocks_condsK hC hA hd cs hout R
      exact tail_notElemK hC hA hd _ R hblk hlen (rbTail_residueFreeK hC hA hd hnl hcs hout R) hrf hel
  · trivial

end Sound

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **`rbBranchC0K` is sound** (C6c-6-S13's root-block part over `K`; internal, unsigned): on a curve that
`absIrrDecide` accepts with these certificates and `checkAccept` passes, of valid shape (`2 ≤ n`, `low.length = n`),
genus `0`, a nonzero denominator and a residue factor nonlinear over `K`, every answer of `rbBranchC0K` holds in
every realization whose constants fix `K`. -/
theorem rbBranchC0K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L]
    [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (rbBranchC0K inp B mc Bi δ).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact rbBranchC0K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hg hd hnl R

end Risch.GK.C6c
