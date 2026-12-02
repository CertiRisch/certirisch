import Risch.AlgC.M2.RB.RBNotElemAux
import Risch.AlgC.M2.RB.TorsionK
import Risch.AlgC.M2.TorBK
import Risch.AlgC.M2.RB.SupportNKMono
import Risch.AlgC.M2.NonWeier

/-!
# ADR 0058 part B, B5 (for M2-S1): the R-B path's `notPrin` answer, with a rational base point

`rb_notPrin_base`: if factor `i`'s run answers `notPrin` (some coordinate `k` has no `prinOfK`
certificate at `N`), the integrand has no elementary integral. Otherwise M2-S16 makes `Δₖ` torsion, so
`Δₖ/gₖ` is; TD-S over `Kᵢ` (`torsion_iff_red_bK`) at the run's prime (M2-S22e: realized, `goodRed5K`, the
base point's conditions; §11j's `checkNF` for `HintK`/`SepRedK`) with `ordRedK`'s `Nₖ` (M2-S10sK) makes
`Nₖ·Δₖ/gₖ` principal, hence `N·Δₖ/gₖ` (`Nₖ ∣ N`), and `prinOfK` (M2-S11K's completeness, M2-S11Ka/b at the
rebuilt support) would answer.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **A `notPrin` factor, with a base point: no elementary integral.** -/
theorem rb_notPrin_base (inp : AlgInput) (hS : S2 inp) (i : ℕ)
    (hi : i < (resFactors (red inp)).length) (h2 : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree)
    [Fact (Irreducible (resField (red inp) i).poly)] (f : PQ) (hf : superF (red inp).C = some f)
    (x₀ y₀ : ℚ) (hA : basePt (red inp).C = some (x₀, y₀))
    (hnp : rbFactor (red inp) i (S2_red hS).1 f hf = .notPrin) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
  have hfKs : Risch.GC.K.superF ((red inp).C.baseChange (NF (resField (red inp) i))) = some (mapP (K := NF (resField (red inp) i)) f) := cb_superF_bc (K := NF (resField (red inp) i)) (red inp).C hf
  obtain ⟨hn2, hgcd, hg, -⟩ := superM1_shape hSJ.1 hf
  have hdegK : (mapP (K := NF (resField (red inp) i)) f).natDegree = f.natDegree := natDegree_mapRingHom _ f
  -- the run's data
  obtain ⟨N, prec, hN1, hords, k, hkr, hnone⟩ := rbFactor_notPrin (red inp) i hSJ.1 f hf hnp
  simp only [resDivNFC_eq_NF] at hords hkr hnone
  obtain ⟨B, mc, Bi, mci, -, hsf, hlenD, hks⟩ := resDivNF_spec F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert
  have hk : k < ((resFactors (red inp)).getD i 0).natDegree := by rw [← hlenD]; exact hkr
  obtain ⟨hmΔ, hdegΔ, -⟩ := hks k hk
  have hm₁c : Risch.GC.K.checkMults (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) = true := checkMults_divMults _ _ _ hmΔ
  have hdeg₁ : degWK (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) = 0 := degWK_divMults _ _ hdegΔ
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField (red inp) i))) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 ((resDivNF F2 Unit (red inp) i).2.2.getD k default) hsf hmΔ
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField (red inp) i))) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hsf hm₁c
  have hgD : (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) • D₁ = D := by
    ext Q
    rw [Finsupp.smul_apply, congrFun hD Q, congrFun hD₁ Q, nsmul_eq_mul]
    rw [← Risch.GC.K.wdivFun_scaleM]
    congr 1
    exact scaleM_divMults _
  -- the prime and its facts (M2-S22e)
  obtain ⟨fuel, hfuel⟩ := primeRBS_base (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf x₀ y₀ hA
  obtain ⟨-, hpr, -, -, hck, hrest⟩ := primeOfRBS_spec (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf (gwOf f)
    (gwOf_bezout hSJ.1 hf) x₀ y₀ hA 0 fuel (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf) hfuel
  haveI hfp : Fact (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf).Prime := ⟨hpr⟩
  haveI hfp' : Fact (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf)).p.Prime := hfp
  obtain ⟨σ, hR, hp5, hx, hy, hL⟩ := @hrest hfp
  have hhs := hint_sepRed_of_checkNF (resField (red inp) i) (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl (mapP (K := NF (resField (red inp) i)) f) hfKs
    ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf)) σ hR hp5 hck
  -- the order `Nₖ` and the reduction equation (M2-S10sK)
  obtain ⟨Nk, hNk, hNkN, hprec⟩ := hords k hkr
  obtain ⟨hNk1, hred⟩ := ordRedK_sound Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl
    (mapP (K := NF (resField (red inp) i)) f) hfKs ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf)) σ hR hp5 B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hm₁c hdeg₁
    hhs.1 hhs.2 _ Nk hNk D₁ hD₁
  -- the base point over `Kᵢ`
  obtain ⟨hy0, -, -⟩ := basePt_sound (red inp).C f hf x₀ y₀ hA
  have hAK : ((y₀ : ℚ) : NF (resField (red inp) i)) ^ ((red inp).C.baseChange (NF (resField (red inp) i))).n = (mapP (K := NF (resField (red inp) i)) f).eval ((x₀ : ℚ) : NF (resField (red inp) i)) := by
    have := eval_mapRingHom' (Rat.castHom (NF (resField (red inp) i))) f x₀
    rw [show ((red inp).C.baseChange (NF (resField (red inp) i))).n = (red inp).C.n from rfl, ← Rat.cast_pow, hy0]
    simpa using this.symm
  have hgwK : (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))).s * (mapP (K := NF (resField (red inp) i)) f) +
      (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))).t * CPolynomial.derivative (mapP (K := NF (resField (red inp) i)) f) = 1 := by
    rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, gwOf_bezout hSJ.1 hf, map_one]
  have hTD := torsion_iff_red_bK Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (mapP (K := NF (resField (red inp) i)) f) hfKs
    (by rw [hdegK]; exact hgcd) (by rw [hdegK]; exact hg) _ hgwK _ _ hAK (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf)) σ hR hp5 hx hy
    (fun d hd1 hdg => hL d hd1 (by rwa [hdegK] at hdg)) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hm₁c hdeg₁ D₁ hD₁
    Nk hNk1 hred
  -- elementary ⇒ `Δₖ` torsion (M2-S16) ⇒ `Δₖ/gₖ` torsion ⇒ `N·Δₖ/gₖ` principal
  intro hel
  have hS' : superM1 (red inp).C = true := hSJ.1
  have hel' : HasElementaryIntegralAnyConstants L (R.toRed.gVal - g0Val R.toRed) :=
    (elementary_iff_upper hS' hSJ.2 Ck L R.toRed).1 (by rw [gVal_red hS.1 R]; exact hel)
  obtain ⟨M, hM, a, ha⟩ := torsion_of_elementary F2 (red inp) hSJ hlenJ i hi h2 R.toRed hel' k hk D hD
  have htor : ∃ k', 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (k' • D₁) 0 a :=
    ⟨M * (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (scaleOf_pos ((resDivNF F2 Unit (red inp) i).2.2.getD k default)).ne'), a, by
      rw [mul_nsmul', hgD]; exact ha⟩
  obtain ⟨b, hb⟩ := hTD.2 htor
  obtain ⟨c, hc⟩ := hNkN
  have hND : ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (N • D₁) 0 a :=
    ⟨b ^ c, by rw [hc, mul_comm, mul_nsmul']; exact principalRel_nsmul hb c⟩
  -- `prinOfK` would answer (M2-S11K completeness, M2-S11Ka/b)
  have hprec2 : 2 ≤ prec := by
    refine le_trans ?_ hprec
    show 2 ≤ precN _ _
    unfold precN; nlinarith
  obtain ⟨⟨B', mc', Bi', mci', hsf'⟩, hcm', hw'⟩ := wdivFunK_fibreOfNK F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert prec hprec2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)))
  have hpp := precPK_supportNK_ge F2 (red inp) hSJ hlenJ i hi h2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default))) prec hprec
  have hsome := (prinOfK_spec Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl (mapP (K := NF (resField (red inp) i)) f) hfKs
    B' mc' Bi' mci' _ hsf' (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)))
    (by rw [hcm']; exact Risch.GC.K.checkMults_scaleM _ hm₁c) hpp).2
    ⟨N • D₁, hND.choose, by
      funext Q
      rw [hw', Finsupp.smul_apply, congrFun hD₁ Q, nsmul_eq_mul, Mults.smul]
      exact (Risch.GC.K.wdivFun_scaleM _ (resDivNF F2 Unit (red inp) i).2.1 _ _ Q).symm, hND.choose_spec⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

end Risch.AlgC.M2
