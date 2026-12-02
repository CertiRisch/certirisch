import Risch.AlgC.M2.RB.Run2Sound
import Risch.AlgC.M2.RB.OrdKComplete
import Risch.AlgC.M2.RB.RBNotElemA
import Risch.Fac.ZCertComplete

/-!
# ADR 0058 part B, B5 (for M2-S1): the R-B branch never refuses on `S₂`

* `rbPrime_prime`, `rbPrime_facts`: the R-B prime (with or without a base point) is prime, realizes
  `Kᵢ`, has good reduction and passes `checkNF` (M2-S22e; M2-D15e with `nfAt_realizes`);
* `rbFactor_ne_noOrder`: so every coordinate's `ordRedK` answers (M2-S10K, `ordRedK_complete`, with
  `checkNF`'s `HintK`/`SepRedK`);
* `rbAt_ne_noOrder`: the field check passes (`zcertOf_complete`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.NumField

set_option linter.unusedSectionVars false

/-- The R-B prime is prime. -/
lemma rbPrime_prime (inp : AlgInput) (hS : S2 inp) (i : ℕ) [Fact (Irreducible (resField (red inp) i).poly)]
    (f : PQ) (hf : superF (red inp).C = some f) : (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf).Prime := by
  have hSJ := S2_red hS
  rcases hA : basePt (red inp).C with _ | ⟨x₀, y₀⟩
  · have hpok := primeRBS_A (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf hA
    unfold primeOKRBAS primeOKRBA at hpok
    simp only [Bool.and_eq_true] at hpok
    exact (Risch.GC.K.isDegOnePrime_spec (resField (red inp) i) hpok.1.2).1
  · obtain ⟨fuel, hfuel⟩ := primeRBS_base (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf x₀ y₀ hA
    exact (primeOfRBS_spec (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf (gwOf f)
      (gwOf_bezout hSJ.1 hf) x₀ y₀ hA 0 fuel (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hfuel).2.1

/-- The R-B prime's facts. -/
lemma rbPrime_facts (inp : AlgInput) (hS : S2 inp) (i : ℕ) [Fact (Irreducible (resField (red inp) i).poly)]
    (f : PQ) (hf : superF (red inp).C = some f) [hfp : Fact (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)).p.Prime] :
    ∃ σ : NF (resField (red inp) i) →+* ℚ_[(Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)).p], (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)).Realizes σ ∧
      Risch.GC.K.goodRed5K (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) (red inp).C.n (mapP (K := NF (resField (red inp) i)) f) (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))) = true ∧
      checkNF (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) = true := by
  haveI : Fact (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf).Prime := hfp
  have hSJ := S2_red hS
  rcases hA : basePt (red inp).C with _ | ⟨x₀, y₀⟩
  · have hpok := primeRBS_A (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf hA
    unfold primeOKRBAS primeOKRBA at hpok
    simp only [Bool.and_eq_true] at hpok
    obtain ⟨⟨hpA, hdeg1⟩, hck⟩ := hpok
    obtain ⟨σ, hR⟩ := Risch.GC.K.nfAt_realizes (resField (red inp) i) 1 (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hdeg1
    have h5 : goodRed5 (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) (red inp).C.n f (gwOf f) = true := by
      have := hpA; unfold primeOKA at this; simp only [Bool.and_eq_true] at this; exact this.1.1.1
    exact ⟨σ, hR, goodRed5K_of_goodRed5 (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ hR (red inp).C.n f (gwOf f) h5, hck⟩
  · obtain ⟨fuel, hfuel⟩ := primeRBS_base (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf x₀ y₀ hA
    obtain ⟨-, -, -, -, hck, hrest⟩ := primeOfRBS_spec (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf (gwOf f)
      (gwOf_bezout hSJ.1 hf) x₀ y₀ hA 0 fuel (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hfuel
    obtain ⟨σ, hR, hp5, -⟩ := @hrest hfp
    exact ⟨σ, hR, hp5, hck⟩

/-- **Every coordinate's `ordRedK` answers**, so `rbFactor` does not answer `noOrder`. -/
theorem rbFactor_ne_noOrder (inp : AlgInput) (hS : S2 inp) (i : ℕ)
    (hi : i < (resFactors (red inp)).length) (h2 : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree)
    [Fact (Irreducible (resField (red inp) i).poly)] (f : PQ) (hf : superF (red inp).C = some f) :
    rbFactor (red inp) i (S2_red hS).1 f hf ≠ .noOrder := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
  have hfKs : Risch.GC.K.superF ((red inp).C.baseChange (NF (resField (red inp) i))) = some (mapP (K := NF (resField (red inp) i)) f) := cb_superF_bc (K := NF (resField (red inp) i)) (red inp).C hf
  obtain ⟨B, mc, Bi, mci, -, hsf, hlenD, hks⟩ := resDivNF_spec F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert
  haveI hfp : Fact (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf).Prime := ⟨rbPrime_prime inp hS i f hf⟩
  haveI hfp' : Fact (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)).p.Prime := hfp
  obtain ⟨σ, hR, hp5, hck⟩ := rbPrime_facts inp hS i f hf
  have hhs := hint_sepRed_of_checkNF (resField (red inp) i) (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl (mapP (K := NF (resField (red inp) i)) f) hfKs
    (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ hR hp5 hck
  unfold rbFactor
  simp only [resDivNFC_eq_NF]
  split_ifs with hc hd
  · exact fun h => RBOut.noConfusion h
  · exact fun h => RBOut.noConfusion h
  · exfalso
    apply hc
    rw [List.all_eq_true]
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨Δ, hΔ, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
    have hk' : k < ((resFactors (red inp)).getD i 0).natDegree := by rw [← hlenD]; exact hk
    obtain ⟨hmΔ, hdegΔ, -⟩ := hks k hk'
    rw [List.getD_eq_getElem _ _ hk] at hmΔ hdegΔ
    obtain ⟨N, hN⟩ := ordRedK_complete Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C
      hSJ.1 rfl (mapP (K := NF (resField (red inp) i)) f) hfKs (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))) (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ hR hp5 B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf _ (checkMults_divMults _ _ _ hmΔ)
      (degWK_divMults _ _ hdegΔ) hhs.1 hhs.2 _ le_rfl
    exact Option.isSome_iff_exists.2 ⟨N, hN⟩

/-- **`rbAt` never answers `noOrder`** on a factor of `J = red inp`. -/
theorem rbAt_ne_noOrder (inp : AlgInput) (hS : S2 inp)
    (hR : isMonoZ (resPoly (upper (red (red inp)))) = false) (f : PQ) (hf : superF (red inp).C = some f)
    (i : ℕ) (hi : i < (resFactors (red inp)).length) :
    rbAt (red inp) (S2_red hS).1 f hf i ≠ .noOrder := by
  have hSJ := S2_red hS
  obtain ⟨-, hspec⟩ := resFactors_spec (red inp) hSJ.1 hSJ.2 hR
  have hmem : (resFactors (red inp)).getD i 0 ∈ resFactors (red inp) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr, h1, -⟩ := hspec _ hmem
  unfold rbAt
  by_cases h2 : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree
  · have hc : checkIrrZ ((resFactors (red inp)).getD i 0) (zcertOf ((resFactors (red inp)).getD i 0)) = true :=
      zcertOf_complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
    rw [dif_pos ⟨h2, hc⟩]
    haveI := factResField (red inp) i h2 hc
    exact rbFactor_ne_noOrder inp hS i hi h2 f hf
  · rw [dif_neg (fun h => h2 h.1), if_pos (by omega)]
    exact fun h => RBOut.noConfusion h

end Risch.AlgC.M2
