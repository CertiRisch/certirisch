import Risch.GC.C6c5.Pair

/-!
# ADR 0065 C6c-5 (part 3): the shape of `rbFactorC1`'s `ok` answers (build helpers for S1–S3)

* `rbFactorC1_ok`: an `ok m N gs us` answer comes from `resDivCK = some (m, s, mDs)`, has `N ≠ 0`, `gs` the scales,
  and each `us[k]` is the log argument of a `prinOfC` answer on `N·m_k` over one lifted support.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open scoped Differential Risch

/-- **The shape of an `ok` answer of `rbFactorC1`.** -/
theorem rbFactorC1_ok {inp : AlgInput} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] {m N : ℕ} {gs : List ℕ}
    {us : List AElt} (h : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi h2 = .ok m N gs us) :
    ∃ s mDs, C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs) ∧ N ≠ 0 ∧
      gs = mDs.map scaleOf ∧ us.length = mDs.length ∧ ∃ Nl : ℕ, ∀ k, k < mDs.length → ∃ pc,
        prinOfC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
          (MaxCert.bc mc) (OrderBasis.bc Bi) δ
          (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s Nl)
          (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)))
          = some pc ∧
        us.getD k default = aeltOfBK inp.C.n (OrderBasis.bc B) pc.u
          (piPow ((liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s Nl).fins.map
            (·.π)) pc.aexp) := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
    ⟨irreducible_bc_of_accept _ hA⟩
  unfold rbFactorC1 at h
  dsimp only at h
  split at h
  · cases h
  rename_i m0 s mDs hr
  split at h
  · cases h
  rename_i hds
  split at h
  · cases h
  rename_i Bs mcs hf
  split at h
  swap
  · cases h
  rename_i hfl
  have := (C6a.checkFlat_sound _ _ hfl).1
  have : Fact (Irreducible (CM.mapC (Srch.embOf _ _ hfl)
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))).toPolyK) :=
    ⟨irr_mapC_bc_of_accept _ _ hA⟩
  split at h
  swap
  · cases h
  rename_i hbase
  split at h
  swap
  · cases h
  rename_i hall
  split at h
  swap
  · cases h
  rename_i hus
  obtain ⟨rfl, rfl, rfl, rfl⟩ := RBOut.ok.inj h
  refine ⟨s, mDs, hr, ?_, by simp [List.map_map, Function.comp_def], by simp, ?_⟩
  · refine Nat.pos_iff_ne_zero.1 (foldl_lcm_pos _ 1 one_pos fun x hx => ?_)
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall o ho)
    obtain ⟨gd, -, hgd⟩ := List.mem_map.1 ho
    rw [hn', Option.getD_some]
    rw [hn'] at hgd
    have := (ordAtC_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hgd).1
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

end Risch.GC.C6c.D5
