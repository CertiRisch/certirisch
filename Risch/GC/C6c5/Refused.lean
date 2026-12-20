import Risch.GC.C6c5.Sound
import Risch.GC.C6c5.BaseRun
import Risch.GC.C6c5.HBsK

/-!
# ADR 0065 C6c-5 (part 3): S3 `integrateMC1_refused` (signed text, draft v2)

Statement and docstring verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). With the
dependent guards passed (`checkAccept`, `2 ≤ n`, `low.length = n`) and `den ≠ 0`, neither branch refuses:
* `ratBranchC1_ne_refused`: `resDivC_spec_hermC` (the support, the run's pair, `checkSuppK`, `checkMults`),
  `xASearch_spec` (`checkFlat`), S14 `hbase_runQ`, S5 `ordAtC_isSome` (with `checkMaxAt_of_checkSuppK`,
  `checkMults_divMults`, the passed degree gate, `absIrrDecide_one_length`);
* `rbFactorC1_ne_noOrder`, `rbAtC1_ne_noOrder`, `rbBranchC1_ne_refused`: `resDivCK_isSome`, `hBs_runK`,
  `xASearch_spec`, S13 `hbase_runK`, S5 per coordinate (with `hBs_runK_of`, `resDivCK_spec`), `zcertOf_complete`,
  `resFactorsC_spec` with `psiOf_spec`.
The remaining refusals are off `SC ∧ genus ≠ 0` as at genus 0 (`integrateMC0_refused`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

local instance instFactMonicD5F (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- With the guards passed, `ratBranchC1` never refuses. -/
theorem ratBranchC1_ne_refused (inp : AlgInput) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (hr : C4.resRatC inp.C B mc (remC inp B mc) = true) (why : AlgRefuse) :
    ratBranchC1 inp B mc Bi mci δ hA hn hl ≠ .refused why := by
  intro h
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have hB := checkMax_of_accept hA
  obtain ⟨m', s', mD', Bs', mcs', hsome, hfin, -, -, -, hS, hcm, -⟩ :=
    C4.resDivC_spec_hermC hB hn hl (gC inp B mc) hd hr
  have h' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s', mD') := hsome
  unfold ratBranchC1 at h
  dsimp only at h
  split at h
  · rename_i hnone
    rw [h'] at hnone
    cases hnone
  rename_i m s Δ hrs
  rw [h'] at hrs
  cases hrs
  split at h
  · cases h
  rename_i hdeg
  split at h
  · rename_i hfnone
    rw [hfin] at hfnone
    cases hfnone
  rename_i Bs mcs hf
  rw [hfin] at hf
  cases hf
  split at h
  swap
  · rename_i hcs
    exact hcs hS
  rename_i hcs
  split at h
  swap
  · rename_i hfl
    exact hfl (xASearch_spec (P := Qi) inp.C hn hl hA).2.1
  rename_i hfl
  have := (C6a.checkFlat_sound _ _ hfl).1
  have : Fact (Irreducible (CM.mapC ((Srch.embOf _ _ hfl).comp (algebraMap ℚ (NF Qi))) inp.C).toPolyK) :=
    ⟨irr_mapC_of_accept _ hA⟩
  split at h
  swap
  · rename_i hb
    exact hb (hbase_runQ Qi inp.C hn hl hA hfl)
  rename_i hbase
  split at h
  · rename_i hnone
    revert hnone
    rw [← Option.not_isSome_iff_eq_none]
    intro hnone
    exact hnone (ordAtC_isSome _ _ _ _ _ _ _ _ _ _ _ _ (C4.checkMaxAt_of_checkSuppK hS)
      (checkMults_divMults _ _ _ hcm) (by simpa using hdeg) (absIrrDecide_one_length inp.C hacc))
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  · rename_i w hw
    exact residueFreeC_ne_refused _ _ _ _ _ hw

/-- With the guards passed, `rbFactorC1` never answers `noOrder`. -/
theorem rbFactorC1_ne_noOrder (inp : AlgInput) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] :
    rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi h2 ≠ .noOrder := by
  intro ho
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
    ⟨irreducible_bc_of_accept _ hA⟩
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s', mDs', Bi'', mci'', hsome, -, -, -, -, hcm, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hn hl (remC inp B mc) hV.2 hV.1 i hi h2
  unfold rbFactorC1 at ho
  dsimp only at ho
  split at ho
  · rename_i hnone
    rw [hsome] at hnone
    cases hnone
  rename_i m s mDs hr
  rw [hsome] at hr
  cases hr
  split at ho
  · cases ho
  rename_i hds
  split at ho
  · rename_i hfnone
    obtain ⟨Bs, mcs, hf, -⟩ := hBs_runK inp.C hn hl ℚ
    rw [hf] at hfnone
    cases hfnone
  rename_i Bs mcs hf
  split at ho
  swap
  · rename_i hfl
    exact hfl (xASearch_spec (P := C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C hn hl hA).2.1
  rename_i hfl
  have := (C6a.checkFlat_sound _ _ hfl).1
  have : Fact (Irreducible (CM.mapC (Srch.embOf _ _ hfl)
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))).toPolyK) :=
    ⟨irr_mapC_bc_of_accept _ _ hA⟩
  split at ho
  swap
  · rename_i hb
    exact hb (hbase_runK _ inp.C hn hl hA hfl)
  rename_i hbase
  split at ho
  swap
  · rename_i hall
    apply hall
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
    have hkd : mDs'[k] = mDs'.getD k default := (List.getD_eq_getElem _ _ hk).symm
    have hm₁ := checkMults_divMults s' _ (scaleOf (mDs'.getD k default)) (hcm k hk)
    rw [← hkd] at hm₁
    have hdeg : degWK s' (divMults (scaleOf mDs'[k]) mDs'[k]) = 0 := by
      simp only [Bool.not_eq_true, List.any_eq_false] at hds
      simpa using hds _ (List.mem_map.2 ⟨mDs'[k], List.getElem_mem hk, rfl⟩)
    have hone : (MaxCert.bc (K := NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) mc).one.length ≤
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).n := by
      have := absIrrDecide_one_length inp.C hacc
      simp only [MaxCert.bc, List.length_map]
      exact this
    exact ordAtC_isSome _ _ _ _ _ _ _ _ _ _ _ _ (hBs_runK_of inp.C hn hl _ hf) hm₁ hdeg hone
  split at ho
  · cases ho
  · cases ho

/-- With the guards passed, no factor of `rbBranchC1` answers `noOrder`. -/
theorem rbAtC1_isNoOrder (inp : AlgInput) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    (rbAtC1 inp B mc Bi mci δ hA hn hl hd i).isNoOrder = false := by
  have hmem : (C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈ C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  unfold rbAtC1
  dsimp only
  rw [dite_eq_left hi]
  by_cases h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
  · have hc : checkIrrZ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)
        (zcertOf ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) = true :=
      zcertOf_complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
    rw [dite_eq_left ⟨h2, hc⟩]
    have := factResFieldC inp.C B mc (remC inp B mc) i h2 hc
    generalize ho : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi (⟨h2, hc⟩ : _ ∧ _).1 = o
    rcases o with _ | _ | _
    · rfl
    · exact absurd ho (rbFactorC1_ne_noOrder inp hacc hA hn hl hd i hi h2)
    · rfl
  · rw [dite_eq_right (fun h => h2 h.1), ite_eq_left (by omega)]
    rfl

/-- With the guards passed, `rbBranchC1` never refuses. -/
theorem rbBranchC1_ne_refused (inp : AlgInput) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (why : AlgRefuse) : rbBranchC1 inp B mc Bi mci δ hA hn hl hd ≠ .refused why := by
  intro h
  unfold rbBranchC1 at h
  dsimp only at h
  split at h
  · rename_i hp
    obtain ⟨hnd, hspec⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
    obtain ⟨cs, hcs, -⟩ := psiOf_spec C4.F _ hnd hspec
    rw [hp] at hcs
    cases hcs
  split at h
  · rename_i hno
    obtain ⟨o, ho, hoN⟩ := List.any_eq_true.1 hno
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    rw [rbAtC1_isNoOrder inp hacc hA hn hl hd i (List.mem_range.1 hi)] at hoN
    cases hoN
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  · rename_i w hw
    exact residueFreeC_ne_refused _ _ _ _ _ hw

section Run

/-- **C6c-5-S3 `integrateMC1_refused`** (totality at genus ≥ 1; `integrateMC0_refused`'s form): the run refuses only
off `SC ∧ genus ≠ 0`. Uses S5 (C6c-4b S5–S7, C6c-3 S5), H3, S13/S14 (`resDivCK_spec`, `xASearch_spec`), `hBs_of_run`
and its `Kᵢ` analogue, `resDivCK_isSome`, `zcertOf_complete`, `psiOf_spec`. -/
theorem integrateMC1_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC1 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp ≠ 0) inp := by
  unfold integrateMC1 at h
  by_cases hv : inp.C.Valid = false
  · rw [dite_eq_left hv] at h
    cases AlgResult2.refused.inj h
    exact hv
  rw [dite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [dite_eq_left hd] at h
    cases AlgResult2.refused.inj h
    exact hd
  rw [dite_eq_right hd] at h
  split at h
  · rename_i B mc Bi mci δ hacc
    -- the accepted data pass `checkAccept`, under `SC`
    have hchk : SC inp → AC.checkAccept inp.C B mc Bi mci δ = true := fun hS => by
      obtain ⟨hn, hl⟩ := shape_of_SC hS
      obtain ⟨B', mc', Bi', mci', δ', hacc', hck⟩ := R2.absIrrDecide_complete hn hl hS.2
      rw [hacc] at hacc'
      cases hacc'
      exact hck
    by_cases hA : AC.checkAccept inp.C B mc Bi mci δ = true
    swap
    · rw [dite_eq_right hA] at h
      cases AlgResult2.refused.inj h
      rintro ⟨hS, -⟩
      exact hA (hchk hS)
    rw [dite_eq_left hA] at h
    by_cases hn : 2 ≤ inp.C.n
    swap
    · rw [dite_eq_right hn] at h
      cases AlgResult2.refused.inj h
      rintro ⟨hS, -⟩
      exact hn (shape_of_SC hS).1
    rw [dite_eq_left hn] at h
    by_cases hl : inp.C.low.length = inp.C.n
    swap
    · rw [dite_eq_right hl] at h
      cases AlgResult2.refused.inj h
      rintro ⟨hS, -⟩
      exact hl (shape_of_SC hS).2
    rw [dite_eq_left hl] at h
    split_ifs at h with hg0 hz hr
    · exact absurd h (residueFreeC_ne_refused _ _ _ _ _)
    · exact absurd h (ratBranchC1_ne_refused inp hacc hA hn hl hd hr why)
    · exact absurd h (rbBranchC1_ne_refused inp hacc hA hn hl hd why)
    · cases AlgResult2.refused.inj h
      rintro ⟨-, hg⟩
      apply hg0
      unfold genusMC at hg
      rw [hacc] at hg
      simpa using hg
  · rename_i hna
    cases AlgResult2.refused.inj h
    rintro ⟨hS, -⟩
    obtain ⟨hn, hl⟩ := shape_of_SC hS
    obtain ⟨B', mc', Bi', mci', δ', hacc', -⟩ := R2.absIrrDecide_complete hn hl hS.2
    exact hna _ _ _ _ _ hacc'

end Run

end Risch.GC.C6c.D5
