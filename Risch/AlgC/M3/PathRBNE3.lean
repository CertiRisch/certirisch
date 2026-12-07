import Risch.AlgC.M3.PathRBInt3
import Risch.AlgC.M3.OrdTexts3
import Risch.AlgC.M3.TorTexts3
import Risch.AlgC.M3.Torsion3
import Risch.AlgC.M3.PrinKTexts3
import Risch.AlgC.M3.SupportNK3
import Risch.AlgC.M3.PrimeB3

/-!
# ADR 0060 S6b: the R-B path's `notPrin` answer, with a rational base point (milestone 2's `RBNotElem` on K1)

`rb_notPrin_base3`: if factor `i`'s run answers `notPrin` (some coordinate `k` has no `prinOfK3` certificate at
`N`), the integrand has no elementary integral. Otherwise `torsion_of_elementary3` makes `Δₖ` torsion, so `Δₖ/gₖ`
is; TD-S over `Kᵢ` (`torsion_iff_red_bK3`) at the run's prime (`primeOfRBS_spec3`; `checkNF3` for
`HintK`/`HintInfK`/`SepRedK`) with `ordRedK3`'s `Nₖ` (`ordRedK_sound3`) makes `Nₖ·Δₖ/gₖ` principal, hence
`N·Δₖ/gₖ` (`Nₖ ∣ N`), and `prinOfK3` (`prinOfK_spec3`'s completeness at the rebuilt support) would answer.
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.AlgC.M2 Polynomial Risch.NumField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **A `notPrin` factor, with a base point: no elementary integral.** -/
theorem rb_notPrin_base3 (inp : AlgInput) (hS : S2K inp) (i : ℕ)
    (hi : i < (resFactors3 (red inp)).length) (h2 : 2 ≤ ((resFactors3 (red inp)).getD i 0).natDegree)
    [Fact (Irreducible (resField3 (red inp) i).poly)] (f : PQ) (hf : superF (red inp).C = some f)
    (x₀ y₀ : ℚ) (hA : basePt3 (red inp).C = some (x₀, y₀))
    (hnp : rbFactor3 (red inp) i (S2K_red hS).1 f hf (lenInf3_resDivNFU3 F2 (red inp) i (S2K_red hS).1 hf) = .notPrin) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2K_red hS
  have hlenJ := length_red inp
  have := fact_bc3 (red inp).C hSJ.1 (resField3 (red inp) i)
  have hlen' := lenInf3_resDivNFU3 F2 (red inp) i hSJ.1 hf
  have hfKs : Risch.GC.K.superF ((red inp).C.baseChange (NF (resField3 (red inp) i))) = some (mapP (K := NF (resField3 (red inp) i)) f) := cb_superF_bc (K := NF (resField3 (red inp) i)) (red inp).C hf
  obtain ⟨hn2, hg, -⟩ := kumSqf_shape hSJ.1 hf
  have hdegK : (mapP (K := NF (resField3 (red inp) i)) f).natDegree = f.natDegree := natDegree_mapRingHom _ f
  -- the run's data
  obtain ⟨N, prec, hN1, hords, k, hkr, hnone⟩ := rbFactor3_notPrin (red inp) i hSJ.1 f hf _ hnp
  simp only [resDivNFC3_eq] at hords hkr hnone
  obtain ⟨B, mc, Bi, mci, -, hsf, hlenD, hks⟩ := resDivNF_spec3 F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField3 (red inp) i)).toIrrCert
  rw [resDivNF3_unit] at hsf hlenD hks
  have hk : k < ((resFactors3 (red inp)).getD i 0).natDegree := by rw [← hlenD]; exact hkr
  obtain ⟨hmΔ, hdegΔ, -⟩ := hks k hk
  have hm₁c : Risch.GC.K.checkMults (resDivNFU3' F2 (red inp) i).2.1 (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) = true := checkMults_divMults _ _ _ hmΔ
  have hdeg₁ : degWK (resDivNFU3' F2 (red inp) i).2.1 (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) = 0 := degWK_divMults _ _ hdegΔ
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField3 (red inp) i))) B mc Bi mci (resDivNFU3' F2 (red inp) i).2.1 ((resDivNFU3' F2 (red inp) i).2.2.getD k default) hsf hmΔ
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField3 (red inp) i))) B mc Bi mci (resDivNFU3' F2 (red inp) i).2.1 (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) hsf hm₁c
  have hgD : (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) • D₁ = D := by
    ext Q
    rw [Finsupp.smul_apply, congrFun hD Q, congrFun hD₁ Q, nsmul_eq_mul]
    rw [← Risch.GC.K.wdivFun_scaleM]
    congr 1
    exact scaleM_divMults _
  -- the prime and its facts (M2-S22e)
  obtain ⟨fuel, hfuel⟩ := primeRBS3_base (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen' x₀ y₀ hA
  obtain ⟨-, hpr, -, -, hck, hrest⟩ := primeOfRBS_spec3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf (gwOf f)
    (gwOf_bezout3 hSJ.1 hf) x₀ y₀ hA 0 fuel (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen') hfuel
  haveI hfp : Fact (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen').Prime := ⟨hpr⟩
  haveI hfp' : Fact (Risch.GC.K.nfAt (resField3 (red inp) i) (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen')).p.Prime := hfp
  obtain ⟨σ, hR, hp5, hx, hy, hL⟩ := @hrest hfp
  have hhs := hint_sepRed_of_checkNF_K (F2 (resField3 (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField3 (red inp) i))) (mapP (K := NF (resField3 (red inp) i)) f) hfKs
    ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ B mc Bi mci (resDivNFU3' F2 (red inp) i).2.1 hsf (Risch.GC.K.nfAt (resField3 (red inp) i) (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen')) σ hR hp5 (checkNF_of_checkNF3 _ _ _ _ hck)
  have hinf := hintInfK_of_checkNF3 _ ((red inp).C.baseChange (NF (resField3 (red inp) i))) _ _ hfKs hck
  -- the order `Nₖ` and the reduction equation (M2-S10sK)
  obtain ⟨Nk, hNk, hNkN, hprec⟩ := hords k hkr
  obtain ⟨hNk1, hred⟩ := ordRedK_sound3 Risch.NumField.NF.isAlgebraic (F2 (resField3 (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField3 (red inp) i))) (red inp).C hSJ.1 rfl
    (mapP (K := NF (resField3 (red inp) i)) f) hfKs ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ (Risch.GC.K.nfAt (resField3 (red inp) i) (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen')) σ hR hp5 B mc Bi mci (resDivNFU3' F2 (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) hm₁c hdeg₁
    hhs.1 hinf hhs.2 _ Nk hNk D₁ hD₁
  -- the base point over `Kᵢ`
  obtain ⟨hy0, -, -⟩ := basePt3_sound (red inp).C f hf x₀ y₀ hA
  have hAK : ((y₀ : ℚ) : NF (resField3 (red inp) i)) ^ ((red inp).C.baseChange (NF (resField3 (red inp) i))).n = (mapP (K := NF (resField3 (red inp) i)) f).eval ((x₀ : ℚ) : NF (resField3 (red inp) i)) := by
    have := eval_mapRingHom' (Rat.castHom (NF (resField3 (red inp) i))) f x₀
    rw [show ((red inp).C.baseChange (NF (resField3 (red inp) i))).n = (red inp).C.n from rfl, ← Rat.cast_pow, hy0]
    simpa using this.symm
  have hgwK : (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField3 (red inp) i))).s * (mapP (K := NF (resField3 (red inp) i)) f) +
      (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField3 (red inp) i))).t * CPolynomial.derivative (mapP (K := NF (resField3 (red inp) i)) f) = 1 := by
    rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, gwOf_bezout3 hSJ.1 hf, map_one]
  have hTD := torsion_iff_red_bK3 Risch.NumField.NF.isAlgebraic (F2 (resField3 (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField3 (red inp) i))) (mapP (K := NF (resField3 (red inp) i)) f) hfKs
    (by rw [hdegK]; exact hg) _ hgwK _ _ hAK (Risch.GC.K.nfAt (resField3 (red inp) i) (primeRBS3 (resField3 (red inp) i) (resDivNFU3' F2 (red inp) i).2.1 (mapP (K := NF (resField3 (red inp) i)) f) (red inp).C hSJ.1 f hf hlen')) σ hR hp5 hx hy
    (fun d hd1 hdg => hL d hd1 (by rwa [hdegK] at hdg)) B mc Bi mci (resDivNFU3' F2 (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) hm₁c hdeg₁ D₁ hD₁
    Nk hNk1 hred
  -- elementary ⇒ `Δₖ` torsion (M2-S16) ⇒ `Δₖ/gₖ` torsion ⇒ `N·Δₖ/gₖ` principal
  intro hel
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS.1
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  have hel' : HasElementaryIntegralAnyConstants L (R.toRed.gVal - g0Val R.toRed) :=
    (M1.elementary_iff_upper3 hSJ.1 hSJ.2 Ck L R.toRed).1 (by rw [gVal_red_of hT R (R.deg3 hS.1)]; exact hel)
  obtain ⟨M, hM, a, ha⟩ := torsion_of_elementary3 F2 (red inp) hSJ hlenJ i hi h2 R.toRed hel' k hk D (by rw [resDivNF3_unit]; exact hD)
  have htor : ∃ k', 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField3 (red inp) i))) (k' • D₁) 0 a :=
    ⟨M * (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (scaleOf_pos ((resDivNFU3' F2 (red inp) i).2.2.getD k default)).ne'), a, by
      rw [mul_nsmul', hgD]; exact ha⟩
  obtain ⟨b, hb⟩ := hTD.2 htor
  obtain ⟨c, hc⟩ := hNkN
  have hND : ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField3 (red inp) i))) (N • D₁) 0 a :=
    ⟨b ^ c, by rw [hc, mul_comm, mul_nsmul']; exact principalRel_nsmul hb c⟩
  -- `prinOfK` would answer (M2-S11K completeness, M2-S11Ka/b)
  have hprec2 : 2 ≤ prec := by
    refine le_trans ?_ hprec
    refine le_trans ?_ (le_max_left _ _)
    show 2 ≤ M1.precN _ _
    unfold M1.precN; nlinarith
  obtain ⟨⟨B', mc', Bi', mci', hsf'⟩, hcm', hw'⟩ := wdivFunK_fibreOfNK3 F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField3 (red inp) i)).toIrrCert prec hprec2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)))
  have hpp := precPK_supportNK_ge3 F2 (red inp) hSJ hlenJ i hi h2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default))) prec hprec
  rw [resDivNF3_unit] at hsf' hcm' hw' hpp
  have hsome := (prinOfK_spec3 Risch.NumField.NF.isAlgebraic (F2 (resField3 (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField3 (red inp) i))) (red inp).C hSJ.1 rfl (mapP (K := NF (resField3 (red inp) i)) f) hfKs
    B' mc' Bi' mci' _ hsf' (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNFU3' F2 (red inp) i).2.2.getD k default)) ((resDivNFU3' F2 (red inp) i).2.2.getD k default)))
    (by rw [hcm']; exact Risch.GC.K.checkMults_scaleM _ hm₁c) hpp).2
    ⟨N • D₁, hND.choose, by
      funext Q
      rw [hw', Finsupp.smul_apply, congrFun hD₁ Q, nsmul_eq_mul, Mults.smul]
      exact (Risch.GC.K.wdivFun_scaleM _ (resDivNFU3' F2 (red inp) i).2.1 _ _ Q).symm, hND.choose_spec⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

end Risch.AlgC.M3
