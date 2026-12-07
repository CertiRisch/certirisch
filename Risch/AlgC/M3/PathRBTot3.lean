import Risch.AlgC.M3.PathRBOut3
import Risch.AlgC.M3.PathRat3
import Risch.AlgC.M2.RB.RBTotal
import Risch.AlgC.M3.ResFactors3

/-!
# ADR 0060 S6b: the R-B path never refuses on a K1 input (milestone 2's `RBTotal` on K1)

* `fact_bc3`: a K1 curve stays irreducible over a number field;
* `primeRBS3_base`, `primeRBS3_A`: the run's R-B prime passes `primeOKRBS3` (found by `primeOfRB`, so
  `primeOfRBS_spec3` applies) or, without a base point, `primeOKRBAS3`;
* `rbPrime3_facts`: the R-B prime is prime, realizes `Kᵢ`, has good reduction and passes `checkNF3`;
* `rbFactor3_ne_noOrder`: every coordinate's `ordRedK3` answers within `ordFuel3` (`ordRedK_complete3_core`, with
  `checkNF3`'s `HintK`/`HintInfK`/`SepRedK`);
* `rbAt3_ne_noOrder`: the field check passes (`zcertOf_complete`);
* `rbBranch3_ne_refused`: `ψ` exists (`psiOf_spec`) and `solveRest3` never refuses.
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

set_option linter.unusedSectionVars false

/-- A K1 curve stays irreducible over any number field. -/
lemma fact_bc3 (C : Curve) (h : kumSqf C = true) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] : Fact (Irreducible (C.baseChange (NF P)).toPolyK) := by
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf h
  obtain ⟨-, -, hd2⟩ := kumSqf_shape h hf
  exact ⟨irreducible_baseChange_superF (NF P) C f hf hsq (by omega)⟩

/-- With a base point, the run's R-B prime is `primeOfRB`'s answer at some fuel. -/
lemma primeRBS3_base (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : kumSqf C = true) (f : PQ)
    (hf : superF C = some f) (hlen : lenInf3 C.n s fK = true) (x₀ y₀ : ℚ) (hA : basePt3 C = some (x₀, y₀)) :
    ∃ fuel, primeOfRB (primeOKRBS3 P s fK C.n f (gwOf f) x₀ y₀) 0 fuel =
      some (primeRBS3 P s fK C h f hf hlen) := by
  unfold primeRBS3
  split
  · rename_i x y hA'
    rw [hA] at hA'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hA')
    exact ⟨_, primeOfRB_primeRunRB _ 0 _⟩
  · rename_i hA'
    rw [hA] at hA'; cases hA'

/-- Without a base point, the run's R-B prime passes `primeOKRBAS3` at `x0A3`. -/
lemma primeRBS3_A (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : kumSqf C = true) (f : PQ)
    (hf : superF C = some f) (hlen : lenInf3 C.n s fK = true) (hA : basePt3 C = none) :
    primeOKRBAS3 P s fK C.n f (gwOf f) (x0A3 C f (exists_nonWeierA3 C h f hf))
      (primeRBS3 P s fK C h f hf hlen) = true := by
  unfold primeRBS3
  split
  · rename_i x y hA'
    rw [hA] at hA'; cases hA'
  · unfold primeRunRB
    exact Nat.find_spec (p := fun i => primeOKRBAS3 P s fK C.n f (gwOf f)
      (x0A3 C f (exists_nonWeierA3 C h f hf)) (0 + 1 + i) = true) _

/-- **The R-B prime's facts:** prime, realizing `Kᵢ`, good reduction, `checkNF3`. -/
lemma rbPrime3_facts (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : kumSqf C = true) (f : PQ)
    (hf : superF C = some f) (hlen : lenInf3 C.n s fK = true) :
    (primeRBS3 P s fK C h f hf hlen).Prime ∧
    ∀ [hpr : Fact (Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)).p.Prime],
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)).p],
        (Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)) C.n (mapP (K := NF P) f)
          (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF P)) = true ∧
        checkNF3 (Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)) C.n s fK = true := by
  rcases hA : basePt3 C with _ | ⟨x₀, y₀⟩
  · have hpok := primeRBS3_A P s fK C h f hf hlen hA
    unfold primeOKRBAS3 primeOKRBA3 at hpok
    simp only [Bool.and_eq_true] at hpok
    obtain ⟨⟨hpA, hdeg1⟩, hck⟩ := hpok
    have h5 : goodRed5 (primeRBS3 P s fK C h f hf hlen) C.n f (gwOf f) = true := by
      have := hpA; unfold primeOKA3 at this; simp only [Bool.and_eq_true] at this; exact this.1.1.1
    refine ⟨(Risch.GC.K.isDegOnePrime_spec P hdeg1).1, fun {hpr} => ?_⟩
    haveI : Fact (primeRBS3 P s fK C h f hf hlen).Prime := hpr
    obtain ⟨σ, hR⟩ := Risch.GC.K.nfAt_realizes P 1 (primeRBS3 P s fK C h f hf hlen) hdeg1
    exact ⟨σ, hR, goodRed5K_of_goodRed5 (Risch.GC.K.nfAt P (primeRBS3 P s fK C h f hf hlen)) σ hR C.n f
      (gwOf f) h5, hck⟩
  · obtain ⟨fuel, hfuel⟩ := primeRBS3_base P s fK C h f hf hlen x₀ y₀ hA
    obtain ⟨-, hpr, -, -, hck, hrest⟩ := primeOfRBS_spec3 P s fK C h f hf (gwOf f) (gwOf_bezout3 h hf)
      x₀ y₀ hA 0 fuel _ hfuel
    refine ⟨hpr, fun {hfp} => ?_⟩
    obtain ⟨σ, hR, hp5, -⟩ := @hrest hfp
    exact ⟨σ, hR, hp5, hck⟩

/-- **Every coordinate's `ordRedK3` answers**, so `rbFactor3` does not answer `noOrder`. -/
theorem rbFactor3_ne_noOrder (J : AlgInput) (hS : S2K J) (hlen : J.num.length ≤ J.C.n) (i : ℕ)
    (hi : i < (resFactors3 J).length) (h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree)
    [Fact (Irreducible (resField3 J i).poly)] (f : PQ) (hf : superF J.C = some f) :
    rbFactor3 J i hS.1 f hf (lenInf3_resDivNFU3 F2 J i hS.1 hf) ≠ .noOrder := by
  classical
  haveI := fact_bc3 J.C hS.1 (resField3 J i)
  have hfKs : Risch.GC.K.superF (J.C.baseChange (NF (resField3 J i))) = some (mapP (K := NF (resField3 J i)) f) :=
    cb_superF_bc (K := NF (resField3 J i)) J.C hf
  obtain ⟨B, mc, Bi, mci, -, hsf, hlenD, hks⟩ := resDivNF_spec3 F2 J hS hlen i hi h2
    (F2 (resField3 J i)).toIrrCert
  rw [resDivNF3_unit] at hsf hlenD hks
  have hlen' := lenInf3_resDivNFU3 F2 J i hS.1 hf
  obtain ⟨hpr, hrest⟩ := rbPrime3_facts (resField3 J i) (resDivNFU3' F2 J i).2.1 (mapP f) J.C hS.1 f hf hlen'
  haveI hfp : Fact (Risch.GC.K.nfAt (resField3 J i)
      (primeRBS3 (resField3 J i) (resDivNFU3' F2 J i).2.1 (mapP f) J.C hS.1 f hf hlen')).p.Prime := ⟨hpr⟩
  obtain ⟨σ, hR, hp5, hck⟩ := @hrest hfp
  have hdeg1 : 1 ≤ (mapP (K := NF (resField3 J i)) f).natDegree := by
    obtain ⟨-, -, hd2⟩ := kumSqf_shape hS.1 hf
    rw [natDegree_mapP]; omega
  obtain ⟨hint, hsep⟩ := hint_sepRed_of_checkNF_K (F2 (resField3 J i)).toIrrCert
    (J.C.baseChange (NF (resField3 J i))) (mapP f) hfKs _ B mc Bi mci _ hsf _ σ hR hp5
    (checkNF_of_checkNF3 _ _ _ _ hck)
  have hinf := hintInfK_of_checkNF3 _ (J.C.baseChange (NF (resField3 J i))) _ _ hfKs hck
  unfold rbFactor3
  simp only [resDivNFC3_eq]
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
    have hk' : k < ((resFactors3 J).getD i 0).natDegree := by rw [← hlenD]; exact hk
    obtain ⟨hmΔ, hdegΔ, -⟩ := hks k hk'
    rw [List.getD_eq_getElem _ _ hk] at hmΔ hdegΔ
    obtain ⟨N, hN⟩ := ordRedK_complete3_core _ hR (J.C.baseChange (NF (resField3 J i))) (mapP f) hfKs hdeg1 _ hp5
      B mc Bi mci _ hsf _ (checkMults_divMults _ _ _ hmΔ) (degWK_divMults _ _ hdegΔ) hint hinf hsep _ le_rfl
    exact Option.isSome_iff_exists.2 ⟨N, hN⟩

/-- **`rbAt3` never answers `noOrder`** on a factor of the joined list. -/
theorem rbAt3_ne_noOrder (J : AlgInput) (hS : S2K J) (hlen : J.num.length ≤ J.C.n)
    (hR : isMonoZ (resPoly3 J) = false) (f : PQ) (hf : superF J.C = some f)
    (i : ℕ) (hi : i < (resFactors3 J).length) :
    rbAt3 J hS.1 f hf i ≠ .noOrder := by
  obtain ⟨-, hspec⟩ := resFactors_spec3 J hS.1 hS.2 hR
  have hmem : (resFactors3 J).getD i 0 ∈ resFactors3 J := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr, -, -⟩ := hspec _ hmem
  unfold rbAt3
  by_cases h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree
  · have hc : checkIrrZ ((resFactors3 J).getD i 0) (zcertOf ((resFactors3 J).getD i 0)) = true :=
      zcertOf_complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
    rw [dif_pos ⟨h2, hc⟩]
    haveI := factResField3 J i h2 hc
    exact rbFactor3_ne_noOrder J hS hlen i hi h2 f hf
  · rw [dif_neg (fun h => h2 h.1), if_pos (by omega)]
    exact fun h => RBOut.noConfusion h

/-- **The R-B path is total** on a K1 input whose residues are not all zero. -/
theorem rbBranch3_ne_refused {inp J : AlgInput} (hS : S2K J) (hlen : J.num.length ≤ J.C.n)
    (hR : isMonoZ (resPoly3 J) = false) (why : AlgRefuse) : rbBranch3 inp J ≠ .refused why := by
  obtain ⟨hnd, hspec⟩ := resFactors_spec3 J hS.1 hS.2 hR
  obtain ⟨cs, hcs, -⟩ := psiOf_spec F2 (resFactors3 J) hnd fun R hR => ⟨(hspec R hR).1, (hspec R hR).2.1⟩
  unfold rbBranch3
  rw [dif_pos hS.1]
  split
  · rename_i hf
    obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS.1
    rw [hf] at hT; cases hT
  · rename_i f hf
    simp only [hcs]
    have hno : ((List.range (resFactors3 J).length).map (rbAt3 J hS.1 f hf)).any RBOut.isNoOrder = false := by
      rw [List.any_eq_false]
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      have := rbAt3_ne_noOrder J hS hlen hR f hf i (List.mem_range.1 hi)
      cases h : rbAt3 J hS.1 f hf i <;> simp_all [RBOut.isNoOrder]
    rw [if_neg (by simp [hno])]
    split
    · simp
    · exact solveRest3_ne_refused why

end Risch.AlgC.M3
