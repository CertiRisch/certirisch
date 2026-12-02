import Risch.AlgC.M2.RB.RBTotal
import Risch.AlgC.M1.OrdRedComplete

/-!
# ADR 0058 part B, B5: M2-S1, `completeOn_M2`

`integrateM2_ne_refused`: on `S₂` the run never refuses. `solveRest2` never refuses; the rational
branch's `ordRed` answers (M1-S10, `ordRed_complete`, at `upper J`'s residue divisor, which is `J`'s);
the R-B branch's `ψ` exists (`psiOf_spec`) and no factor answers `noOrder` (`rbAt_ne_noOrder`).
With `integrateM2_sound`, the headline `completeOn_M2`.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.NumField

set_option linter.unusedSectionVars false

/-- `solveRest2` never refuses. -/
lemma solveRest2_ne_refused (inp J : AlgInput) (extra : List (PQ × List (PQ × AElt))) (why : AlgRefuse) :
    solveRest2 inp J extra ≠ .refused why := by
  unfold solveRest2
  split
  · rename_i rc hrc
    have hne := solveRest_ne_refused (inp := inp) [] (by rw [hrc]; rfl)
    rcases h : solveRest inp J [] with a | _ | w
    · simp [toR2, addBlocks]
    · simp [toR2, addBlocks]
    · exact absurd h (hne w)
  · split <;> simp

/-- The rational branch's `ordRed` answers (`upper J` in `S1`). -/
lemma ratBranch_ordRed {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    {T : PQ} (hT : superF (red inp).C = some T) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p (red inp).C.n T (gwOf T) = true)
    (hB : max (witBound (resDivOf F2 (red inp)).2.1) (sepBound (resDivOf F2 (red inp)).2.1 T) < p) :
    ∃ N, ordRed p (red inp).C (resDivOf F2 (red inp)).2.1 (resDivOf F2 (red inp)).2.2
      (ordFuel p (red inp).C.n T.natDegree) = some N := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  haveI : Fact (Irreducible (upper (red inp)).C.toPolyK) := hirr
  obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec F2 (S1_upper inp hS hd hU) (length_upper_red inp hS)
  rw [resDivOf_upper] at hdeg
  have hs := checkSuppP_resDivOf F2 hS' hd'
  have hm := checkMults_resDivOf F2 (red inp)
  exact ordRed_complete _ (red inp).C T hT (gwOf T) hp5 _ hs _ hm hdeg
    (polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB))
    (sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
      (lt_of_le_of_lt (le_max_right _ _) hB)) _ le_rfl

lemma ratBranchB2_ne_refused {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    {x₀ y₀ : ℚ} (hA : basePt (red inp).C = some (x₀, y₀)) (why : AlgRefuse) :
    ratBranchB2 inp (red inp) hS ≠ .refused why := by
  have hS' : superM1 (red inp).C = true := hS
  intro hcon
  unfold ratBranchB2 at hcon
  split at hcon
  · rename_i T x₀ y₀ hT hA
    simp only at hcon
    have hex := primeOfB_exists hS' hT hA
      (max (witBound (resDivOf F2 (red inp)).2.1) (sepBound (resDivOf F2 (red inp)).2.1 T))
    obtain ⟨hB, hp5, -⟩ := primeRun_spec hS' hT hA _ hex
    haveI := Fact.mk (prime_of_goodRed5 hp5)
    split at hcon
    · rename_i hnone
      obtain ⟨N, hN⟩ := ratBranch_ordRed hS hd hU hT _ hp5 hB
      rw [hnone] at hN
      cases hN
    · split at hcon
      · cases hcon
      · exact solveRest2_ne_refused _ _ _ why hcon
  · rename_i hno
    obtain ⟨T, hT, -⟩ := infData_facts hS'
    exact hno T _ _ hT hA

lemma ratBranchA2_ne_refused {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (why : AlgRefuse) : ratBranchA2 inp (red inp) hS ≠ .refused why := by
  have hS' : superM1 (red inp).C = true := hS
  intro hcon
  unfold ratBranchA2 at hcon
  split at hcon
  · rename_i T hT
    simp only at hcon
    have hex := primeOfA_exists hS' hT (x0A (red inp).C T (exists_nonWeierA (red inp).C hS' T hT))
      (nonWeierA_x0A hS' hT)
      (max (witBound (resDivOf F2 (red inp)).2.1) (sepBound (resDivOf F2 (red inp)).2.1 T))
    obtain ⟨hB, hp5, -⟩ := primeRunA_spec hS' hT _ (nonWeierA_x0A hS' hT) _ hex
    haveI := Fact.mk (prime_of_goodRed5 hp5)
    split at hcon
    · rename_i hnone
      obtain ⟨N, hN⟩ := ratBranch_ordRed hS hd hU hT _ hp5 hB
      rw [hnone] at hN
      cases hN
    · split at hcon
      · cases hcon
      · exact solveRest2_ne_refused _ _ _ why hcon
  · rename_i hno
    obtain ⟨T, hT, -⟩ := infData_facts hS'
    rw [hT] at hno
    cases hno

lemma ratBranch2_ne_refused {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (hmono : ¬ isMonoZ (resPoly (upper (red inp))) = true) (why : AlgRefuse) :
    ratBranch2 inp (red inp) hS ≠ .refused why := by
  unfold ratBranch2
  split
  · rename_i c hc
    have h1 := S1_of_ratCert inp hS hd hc hU
    have hne := ra_ne_refused inp h1 why
    rw [integrateA_eq_resBranchA hS h1 hmono] at hne
    intro hcon
    apply hne
    revert hcon
    generalize resBranchA inp (red inp) hS = r
    cases r <;> simp [toR2]
  · split
    · rename_i x hA
      obtain ⟨x₀, y₀⟩ := x
      exact ratBranchB2_ne_refused hS hd hU hA why
    · exact ratBranchA2_ne_refused hS hd hU why

/-- **The R-B branch never refuses on `S₂`.** -/
theorem rbBranch2_ne_refused (inp : AlgInput) (hS : S2 inp)
    (hR : isMonoZ (resPoly (upper (red (red inp)))) = false) (why : AlgRefuse) :
    rbBranch2 inp (red inp) ≠ .refused why := by
  have hSJ := S2_red hS
  intro hcon
  unfold rbBranch2 at hcon
  rw [dif_pos hSJ.1] at hcon
  split at hcon
  · rename_i hno
    obtain ⟨T, hT, -⟩ := infData_facts hSJ.1
    rw [hT] at hno
    cases hno
  · rename_i f hf
    split at hcon
    · rename_i hnone
      obtain ⟨hnd, hspec⟩ := resFactors_spec (red inp) hSJ.1 hSJ.2 hR
      obtain ⟨cs, hcs, -⟩ := psiOf_spec F2 (resFactors (red inp)) hnd
        fun R hR => ⟨(hspec R hR).1, (hspec R hR).2.1⟩
      rw [hnone] at hcs
      cases hcs
    · rename_i cs hcs
      simp only at hcon
      split_ifs at hcon with hno hnp
      · simp only [List.any_eq_true, List.mem_map, List.mem_range] at hno
        obtain ⟨o, ⟨i, hi, rfl⟩, ho⟩ := hno
        have := rbAt_ne_noOrder inp hS hR f hf i hi
        revert ho this
        generalize rbAt (red inp) hSJ.1 f hf i = o
        cases o <;> simp [RBOut.isNoOrder]
      · exact solveRest2_ne_refused _ _ _ why hcon

/-- **M2-S1, `total`: on `S₂` the run never refuses.** -/
theorem integrateM2_ne_refused (inp : AlgInput) (hS : S2 inp) (why : AlgRefuse) :
    integrateM2 inp ≠ .refused why := by
  obtain ⟨hsup, hd⟩ := hS
  unfold integrateM2
  rw [dif_pos hsup, if_neg hd]
  split_ifs with hmono
  · exact solveRest2_ne_refused _ _ _ why
  · unfold resBranch2
    split_ifs with hU
    · exact ratBranch2_ne_refused hsup hd hU hmono why
    · refine rbBranch2_ne_refused inp ⟨hsup, hd⟩ ?_ why
      rw [red_red]; simpa using hmono

/-- **M2-S1. Milestone 2's headline**: `integrateM2` is complete on `S₂`. -/
theorem completeOn_M2 : CompleteOn2 S2 integrateM2 where
  sound inp Ck L _ _ _ _ _ _ _ R := integrateM2_sound inp R
  total inp _ hS why := integrateM2_ne_refused inp hS why
  refused_of_invalid inp hv := by
    by_cases hS : superM1 inp.C = true
    · have hd : inp.den = 0 := by
        by_contra hd; exact hv (valid_of_superM1 inp hS hd)
      refine ⟨.zeroDenominator, ?_⟩
      unfold integrateM2; rw [dif_pos hS, if_pos hd]
    · refine ⟨.outOfScope, ?_⟩
      unfold integrateM2; rw [dif_neg hS]
  refused_meaning inp why h := by
    by_cases hS2 : S2 inp
    · exact absurd h (integrateM2_ne_refused inp hS2 why)
    by_cases hS : superM1 inp.C = true
    · have hd : inp.den = 0 := by
        by_contra hd; exact hS2 ⟨hS, hd⟩
      unfold integrateM2 at h
      rw [dif_pos hS, if_pos hd] at h
      cases h
      exact hd
    · unfold integrateM2 at h
      rw [dif_neg hS] at h
      cases h
      exact hS2

end Risch.AlgC.M2
