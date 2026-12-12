import Risch.AlgC.M4.P8.RbBranchP
import Risch.AlgC.M4.P8.PrimeRBPSpec
import Risch.AlgC.M4.P8.ResDivPKEntry
import Risch.AlgC.M4.P8.ResResInfPK
import Risch.AlgC.M4.P6.OrdCompMainP
import Risch.AlgC.M4.P5.Run
import Risch.AlgC.M2.RB.PsiOf
import Risch.AlgC.M2.RB.RBNotElemAux
import Risch.Fac.ZCertComplete

/-!
# ADR 0062 P8-S5: `rbBranchP` never refuses on class P

* `resFactorsP_spec`: the joined factors are distinct, monic and irreducible, and each root of one is a residue
  (M3's `resFactors_spec3`; the proof uses no hypothesis on the input);
* `rbFactorP_ne_noOrder`: every coordinate's `ordRedP` answers within `ordFuelP` at the R-B prime (`ordRedP_complete`,
  with `primeRBP_spec`'s `RedHypP` on `supportPK … 0`, which is `resDivPK`'s support);
* `rbAtP_ne_noOrder`: the field check passes (`zcertOf_complete`);
* `rbBranchP_ne_refused`: `ψ` exists (`psiOf_spec`) and P5's `residueFreeP` never refuses.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField

/-- **The joined factor list** (M3's `resFactors_spec3` on P). -/
theorem resFactorsP_spec (inp : AlgInput) :
    (resFactorsP inp).Nodup ∧ ∀ Ri ∈ resFactorsP inp, (CPolynomial.toPoly Ri).Monic ∧
      Irreducible (CPolynomial.toPoly Ri) ∧ 1 ≤ Ri.natDegree ∧
      ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck),
        cval ρ Ri = 0 → cval ρ (resPolyP inp) = 0 := by
  set g := resPolyP inp
  by_cases h0 : g = 0
  · have : resFactorsP inp = [] := by simp [resFactorsP, g, h0, factorQ]
    rw [this]; simp
  have heq : resFactorsP inp = (factorQ g).map (·.1) := by
    refine List.map_congr_left fun fe hfe => ?_
    rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  rw [heq]
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec g h0
  refine ⟨hnd, fun Ri hRi => ?_⟩
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hRi
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  have hmon : (CPolynomial.toPoly fe.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  refine ⟨hmon, hirr, ?_, fun {Ck} _ _ _ ρ hρ => ?_⟩
  · rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  · have hmem : ρ ∈ rootsZ Ck fe.1 := (mem_rootsZ (M2.ne_zero_of_lc hlc) ρ).2 hρ
    exact (mem_rootsZ h0 ρ).1 ((mem_rootsZ_iff_factorQ h0 ρ).2 ⟨fe, hfe, hmem⟩)

/-- **Every coordinate's order search answers** at the R-B prime. -/
theorem rbFactorP_ne_noOrder (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)] :
    rbFactorP inp hC i ≠ .noOrder := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  haveI hfK := fact_irr_bc (resFieldP inp i) inp hC
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportPK Risch.AlgC.F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC 0
  obtain ⟨hp, ⟨σ, hσ⟩, hgood⟩ := primeRBP_spec Risch.AlgC.F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC
  haveI : Fact (primeRBP Risch.AlgC.F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC).p.Prime := ⟨hp⟩
  have hRH := (hgood σ hσ).1
  have hlen := resDivPK_length Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
  have hcm := resDivPK_checkMults Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
  have hs := resDivPK_s Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
  unfold rbFactorP
  dsimp only
  generalize resDivPK Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp i 0 = r at hlen hcm hs ⊢
  rw [← hs] at hsF hRH
  split_ifs with hdg hall hus
  · exact fun h => RBOut.noConfusion h
  · exact fun h => RBOut.noConfusion h
  · exact fun h => RBOut.noConfusion h
  · exfalso
    apply hall
    rw [List.all_eq_true]
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨Δ, hΔ, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
    have hk' : k < ((resFactorsP inp).getD i 0).natDegree := by rw [← hlen]; exact hk
    have hm := hcm k hk'
    rw [List.getD_eq_getElem _ _ hk] at hm
    have hdeg : degWK r.2.1 (divMults (scaleOf r.2.2[k]) r.2.2[k]) = 0 := by
      by_contra hne
      exact hdg (List.any_eq_true.2 ⟨(scaleOf r.2.2[k], divMults (scaleOf r.2.2[k]) r.2.2[k]),
        List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩, by simpa using hne⟩)
    obtain ⟨N, hN⟩ := ordRedP_complete (primeRBP Risch.AlgC.F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC)
      hσ (inp.C.baseChange (NF (resFieldP inp i)))
      (classPShape_bc _ hCs) (topSep_bc _ hsq) (smoothProjP_bc (resFieldP inp i) inp hC) _ _ _ _ _ hsF _
      (checkMults_divMults _ _ _ hm) hdeg hRH _ le_rfl
    exact Option.isSome_iff_exists.2 ⟨N, hN⟩

/-- **`rbAtP` never answers `noOrder`** on a factor of the joined list. -/
theorem rbAtP_ne_noOrder (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) (hi : i < (resFactorsP inp).length) :
    rbAtP inp hC i ≠ .noOrder := by
  have hmem : (resFactorsP inp).getD i 0 ∈ resFactorsP inp := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr, -, -⟩ := (resFactorsP_spec inp).2 _ hmem
  unfold rbAtP
  by_cases h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree
  · have hc : checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true :=
      zcertOf_complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
    rw [dif_pos ⟨h2, hc⟩]
    haveI := factResFieldP inp i h2 hc
    exact rbFactorP_ne_noOrder inp hC i
  · rw [dif_neg (fun h => h2 h.1), if_pos (by omega)]
    exact fun h => RBOut.noConfusion h

/-- **P8-S5 `rbBranchP_ne_refused`**: on class P, the R-B path never refuses. -/
theorem rbBranchP_ne_refused (inp : AlgInput) (hC : ClassP inp.C) (why : AlgRefuse) : rbBranchP inp hC ≠ .refused why := by
  obtain ⟨hnd, hspec⟩ := resFactorsP_spec inp
  obtain ⟨cs, hcs, -⟩ := psiOf_spec Risch.AlgC.F2.factorSystemNF (resFactorsP inp) hnd
    fun R hR => ⟨(hspec R hR).1, (hspec R hR).2.1⟩
  unfold rbBranchP
  simp only [hcs]
  have hno : ((List.range (resFactorsP inp).length).map (rbAtP inp hC)).any RBOut.isNoOrder = false := by
    rw [List.any_eq_false]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := rbAtP_ne_noOrder inp hC i (List.mem_range.1 hi)
    cases h : rbAtP inp hC i <;> simp_all [RBOut.isNoOrder]
  rw [if_neg (by simp [hno])]
  split
  · simp
  · split
    · simp
    · simp
    · rename_i w hw
      exact absurd hw (P5.residueFreeP_ne_refused _ w)

end Risch.AlgC.M4.P8
