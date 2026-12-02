import Risch.AlgC.M2.RB.RBNotElemAux2

/-!
# ADR 0058 part B, B5 (for M2-S1): the R-B path's `notPrin` answer, in general

`rb_notPrin_core`: a `notPrin` factor gives no elementary integral once, for every coordinate, TD-S turns
torsion of `Δₖ/gₖ` into principality of `Nₖ·Δₖ/gₖ` (`hTDS`); M2-S16 and `prinOfK`'s completeness do the
rest. `rb_notPrin_A`: without a rational base point, `hTDS` at the route (a) prime: if `Yⁿ − a`'s Hensel
factor is linear, TD-S over `Kᵢ` at `(x₀, r)` (M2-S20b at `P' = P`); otherwise over the compositum
(M2-S20, M2-S20b), with the reduction equation from M2-S7Kb, the support from the link
(`exists_checkedK'_divBCK`), and the descent M2-S7K (§11k).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **A `notPrin` factor: no elementary integral, given TD-S per coordinate.** -/
theorem rb_notPrin_core (inp : AlgInput) (hS : S2 inp) (i : ℕ)
    (hi : i < (resFactors (red inp)).length) (h2 : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree)
    [Fact (Irreducible (resField (red inp) i).poly)] (f : PQ) (hf : superF (red inp).C = some f)
    (hnp : rbFactor (red inp) i (S2_red hS).1 f hf = .notPrin)
    (hTDS : ∀ k < ((resFactors (red inp)).getD i 0).natDegree, ∀ Nk : ℕ,
      ordRedK (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) ((red inp).C.baseChange (NF (resField (red inp) i))) (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default))
        (ordFuel (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) ((red inp).C.baseChange (NF (resField (red inp) i))).n (mapP (K := NF (resField (red inp) i)) f).natDegree) = some Nk →
      ∀ [Fact (Irreducible ((red inp).C.baseChange (NF (resField (red inp) i))).toPolyK)] (D₁ : Risch.GC.K.Divisor ((red inp).C.baseChange (NF (resField (red inp) i)))),
        ⇑D₁ = Risch.GC.K.wdivFun ((red inp).C.baseChange (NF (resField (red inp) i))) (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) →
        (∃ k', 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (k' • D₁) 0 a) →
        ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (Nk • D₁) 0 a)
    (R : AlgReal inp Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  have := fact_bc (red inp) hSJ.1 (resField (red inp) i)
  have hfKs : Risch.GC.K.superF ((red inp).C.baseChange (NF (resField (red inp) i))) = some (mapP (K := NF (resField (red inp) i)) f) := cb_superF_bc (K := NF (resField (red inp) i)) (red inp).C hf
  obtain ⟨N, prec, hN1, hords, k, hkr, hnone⟩ := rbFactor_notPrin (red inp) i hSJ.1 f hf hnp
  simp only [resDivNFC_eq_NF] at hords hkr hnone
  obtain ⟨B, mc, Bi, mci, -, hsf, hlenD, hks⟩ := resDivNF_spec F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert
  have hk : k < ((resFactors (red inp)).getD i 0).natDegree := by rw [← hlenD]; exact hkr
  obtain ⟨hmΔ, -, -⟩ := hks k hk
  have hm₁c : Risch.GC.K.checkMults (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) = true := checkMults_divMults _ _ _ hmΔ
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField (red inp) i))) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 ((resDivNF F2 Unit (red inp) i).2.2.getD k default) hsf hmΔ
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of ((red inp).C.baseChange (NF (resField (red inp) i))) B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hsf hm₁c
  have hgD : (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) • D₁ = D := by
    ext Q
    rw [Finsupp.smul_apply, congrFun hD Q, congrFun hD₁ Q, nsmul_eq_mul]
    rw [← Risch.GC.K.wdivFun_scaleM]
    congr 1
    exact scaleM_divMults _
  obtain ⟨Nk, hNk, hNkN, hprec⟩ := hords k hkr
  intro hel
  have hel' : HasElementaryIntegralAnyConstants L (R.toRed.gVal - g0Val R.toRed) :=
    (elementary_iff_upper hSJ.1 hSJ.2 Ck L R.toRed).1 (by rw [gVal_red hS.1 R]; exact hel)
  obtain ⟨M, hM, a, ha⟩ := torsion_of_elementary F2 (red inp) hSJ hlenJ i hi h2 R.toRed hel' k hk D hD
  have htor : ∃ k', 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (k' • D₁) 0 a :=
    ⟨M * (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (scaleOf_pos ((resDivNF F2 Unit (red inp) i).2.2.getD k default)).ne'), a, by
      rw [mul_nsmul', hgD]; exact ha⟩
  obtain ⟨b, hb⟩ := hTDS k hk Nk hNk D₁ hD₁ htor
  obtain ⟨c, hc⟩ := hNkN
  have hND : ∃ a, Risch.GC.K.PrincipalRel ((red inp).C.baseChange (NF (resField (red inp) i))) (N • D₁) 0 a :=
    ⟨b ^ c, by rw [hc, mul_comm, mul_nsmul']; exact principalRel_nsmul hb c⟩
  have hprec2 : 2 ≤ prec := by
    refine le_trans ?_ hprec
    show 2 ≤ precN _ _
    unfold precN; nlinarith
  obtain ⟨⟨B', mc', Bi', mci', hsf'⟩, hcm', hw'⟩ := wdivFunK_fibreOfNK F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert prec hprec2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)))
  have hpp := precPK_supportNK_ge F2 (red inp) hSJ hlenJ i hi h2 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default))) prec hprec
  have hsome := (prinOfK_spec Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl
    (mapP (K := NF (resField (red inp) i)) f) hfKs B' mc' Bi' mci' _ hsf' (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)))
    (by rw [hcm']; exact Risch.GC.K.checkMults_scaleM _ hm₁c) hpp).2
    ⟨N • D₁, hND.choose, by
      funext Q
      rw [hw', Finsupp.smul_apply, congrFun hD₁ Q, nsmul_eq_mul, Mults.smul]
      exact (Risch.GC.K.wdivFun_scaleM _ (resDivNF F2 Unit (red inp) i).2.1 _ _ Q).symm, hND.choose_spec⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

/-- **A `notPrin` factor without a rational base point: no elementary integral.** -/
theorem rb_notPrin_A (inp : AlgInput) (hS : S2 inp) (i : ℕ)
    (hi : i < (resFactors (red inp)).length) (h2 : 2 ≤ ((resFactors (red inp)).getD i 0).natDegree)
    [Fact (Irreducible (resField (red inp) i).poly)] (f : PQ) (hf : superF (red inp).C = some f)
    (hA : basePt (red inp).C = none)
    (hnp : rbFactor (red inp) i (S2_red hS).1 f hf = .notPrin) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  have hSJ := S2_red hS
  have hlenJ := length_red inp
  refine rb_notPrin_core inp hS i hi h2 f hf hnp (fun k hk Nk hNk _ D₁ hD₁ htor => ?_) R
  have hfKs : Risch.GC.K.superF ((red inp).C.baseChange (NF (resField (red inp) i))) = some (mapP (K := NF (resField (red inp) i)) f) := cb_superF_bc (K := NF (resField (red inp) i)) (red inp).C hf
  obtain ⟨hn2, hgcd, hg, -⟩ := superM1_shape hSJ.1 hf
  have hdegK : (mapP (K := NF (resField (red inp) i)) f).natDegree = f.natDegree := natDegree_mapRingHom _ f
  obtain ⟨B, mc, Bi, mci, -, hsf, -, hks⟩ := resDivNF_spec F2 (red inp) hSJ hlenJ i hi h2
    (F2 (resField (red inp) i)).toIrrCert
  obtain ⟨hmΔ, hdegΔ, -⟩ := hks k hk
  have hm₁c : Risch.GC.K.checkMults (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) = true := checkMults_divMults _ _ _ hmΔ
  have hdeg₁ : degWK (resDivNF F2 Unit (red inp) i).2.1 (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) = 0 := degWK_divMults _ _ hdegΔ
  -- the route (a) prime
  have hpok := primeRBS_A (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C hSJ.1 f hf hA
  unfold primeOKRBAS primeOKRBA at hpok
  simp only [Bool.and_eq_true] at hpok
  obtain ⟨⟨hpA, hdeg1⟩, hck⟩ := hpok
  have hfp : Fact (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf).Prime := ⟨(Risch.GC.K.isDegOnePrime_spec (resField (red inp) i) hdeg1).1⟩
  have hfp' : Fact (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)).p.Prime := hfp
  obtain ⟨σ, hR⟩ := Risch.GC.K.nfAt_realizes (resField (red inp) i) 1 (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hdeg1
  have h5 : goodRed5 (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) (red inp).C.n f (gwOf f) = true := by
    have := hpA; unfold primeOKA at this; simp only [Bool.and_eq_true] at this; exact this.1.1.1
  have hp5 := goodRed5K_of_goodRed5 (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ hR (red inp).C.n f (gwOf f) h5
  have hhs := hint_sepRed_of_checkNF (resField (red inp) i) (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C hSJ.1 rfl
    (mapP (K := NF (resField (red inp) i)) f) hfKs ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf
    (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ hR hp5 hck
  obtain ⟨hNk1, hred⟩ := ordRedK_sound Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i))) (red inp).C
    hSJ.1 rfl (mapP (K := NF (resField (red inp) i)) f) hfKs ⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ (Risch.GC.K.nfAt (resField (red inp) i) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)) σ
    hR hp5 B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hm₁c hdeg₁ hhs.1 hhs.2 _ Nk hNk D₁ hD₁
  have hgwK : (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))).s * (mapP (K := NF (resField (red inp) i)) f) +
      (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF (resField (red inp) i))).t *
        CPolynomial.derivative (mapP (K := NF (resField (red inp) i)) f) = 1 := by
    show mapP (gwOf f).s * mapP f + mapP (gwOf f).t * CPolynomial.derivative (mapP f) = 1
    rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, gwOf_bezout hSJ.1 hf, map_one]
  -- `Yⁿ − a`'s Hensel factor
  obtain ⟨F, hFm, hFi, hFd⟩ := hensel_of_primeOKA (red inp).C.n f (gwOf f) (x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hpA
  by_cases hdF : 2 ≤ F.natDegree
  · -- the compositum `K' = NF P'` (M2-S20)
    have : Fact (Irreducible (red inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hSJ.1)⟩
    obtain ⟨G, hG⟩ := exists_params_poly F hFm hdF
    haveI : Fact (Irreducible G.poly) := ⟨hG ▸ hFi⟩
    have hGd : G.poly ∣ Polynomial.X ^ (red inp).C.n - Polynomial.C (f.eval ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)) := hG ▸ hFd
    obtain ⟨P', hP'i, ι₁, ι₂, hext⟩ := exists_compositum (resField (red inp) i) G (red inp).C.n (by omega) _ hGd
    obtain ⟨ζ, β, hζ, hβ⟩ := zetaBeta_of_primeOKA (red inp).C.n f (gwOf f) (x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hpA
    obtain ⟨σ', hσ', hαp⟩ := hext (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) σ ⟨ζ, β, hζ, hβ⟩
    have hgen : (NF.gen : NF G) ^ (red inp).C.n = (((f.eval ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)) : ℚ) : NF G) := by
      have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hGd (aeval_gen_NF G)
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero, eq_ratCast] at h0
      exact h0
    have hαK : ι₂ NF.gen ^ (red inp).C.n = (((f.eval ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)) : ℚ) : NF P') := by
      rw [← map_pow, hgen, map_ratCast]
    haveI := fact_bc (red inp) hSJ.1 P'
    haveI hfp3 : Fact (degOneOfσ (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) σ').p.Prime := hfp
    obtain ⟨hR', hp5', hx', hy', hL'⟩ := tdsHyps_compositum P' (red inp).C hSJ.1 f hf (gwOf f)
      (gwOf_bezout hSJ.1 hf) (x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) (nonWeierA_x0A hSJ.1 hf) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hpA (ι₂ NF.gen) hαK σ'
    have hred' := redEq_baseChangeK (resField (red inp) i) P' ι₁ (red inp).C hSJ.1 f hf σ σ' hσ' D₁ Nk hred
    obtain ⟨B', mc', Bi', mci', sK', mK', hsf', hm', hdeg', hdiv⟩ :=
      exists_checkedK'_divBCK (red inp) i P' hSJ ι₁ σ σ' hσ' (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hm₁c hdeg₁ D₁ hD₁
    have hfK' : Risch.GC.K.superF ((red inp).C.baseChange (NF P')) = some (mapP (K := NF P') f) := cb_superF_bc (K := NF P') (red inp).C hf
    have hdegK' : (mapP (K := NF P') f).natDegree = f.natDegree := natDegree_mapRingHom _ f
    have hgwK' : (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF P')).s * (mapP (K := NF P') f) +
        (⟨mapP (gwOf f).s, mapP (gwOf f).t⟩ : Risch.GC.K.GoodWK (NF P')).t *
          CPolynomial.derivative (mapP (K := NF P') f) = 1 := by
      show mapP (gwOf f).s * mapP f + mapP (gwOf f).t * CPolynomial.derivative (mapP f) = 1
      rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, gwOf_bezout hSJ.1 hf, map_one]
    have hAK' : ι₂ NF.gen ^ ((red inp).C.baseChange (NF P')).n = (mapP (K := NF P') f).eval ((((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℤ) : ℚ) : NF P') := by
      have := eval_mapRingHom' (Rat.castHom (NF P')) f ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)
      rw [show ((red inp).C.baseChange (NF P')).n = (red inp).C.n from rfl, hαK]
      simpa using this.symm
    have hTD' := torsion_iff_red_bK Risch.NumField.NF.isAlgebraic (F2 P').toIrrCert ((red inp).C.baseChange (NF P'))
      (mapP (K := NF P') f) hfK' (by rw [hdegK']; exact hgcd) (by rw [hdegK']; exact hg) _ hgwK' _ _ hAK'
      (degOneOfσ (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) σ') σ' hR' hp5' hx' hy' (fun d hd1 hdg => hL' d hd1 (by rwa [hdegK'] at hdg))
      B' mc' Bi' mci' sK' hsf' mK' hm' hdeg' _ hdiv Nk hNk1 hred'
    -- `divBCK D₁` is torsion; then descend (M2-S7K, §11k)
    obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) (rk_hC ι₁ (red inp).C)
    have hF : RelMapK ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) ιF := ⟨hx, hy, hc⟩
    have hcov := fun Q' => exists_place_overK NF.isAlgebraic ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) (rk_hC ι₁ (red inp).C) ιF hx hy hc Q'
    obtain ⟨k', hk', a, ha⟩ := htor
    obtain ⟨b, hb⟩ := hTD'.2 ⟨k', hk', ιF a, by
      rw [← divBCK_nsmul ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) ιF hF hcov]
      exact principal_divBCK ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) ιF hF hcov _ a ha⟩
    exact principal_of_baseChangeK NF.isAlgebraic ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) (rk_hC ι₁ (red inp).C) (Nk • D₁)
      ⟨b, by rw [divBCK_nsmul ι₁ ((red inp).C.baseChange (NF (resField (red inp) i))) ((red inp).C.baseChange (NF P')) ιF hF hcov]; exact hb⟩
  · -- linear: `a = rⁿ`, TD-S over `Kᵢ` at `(x₀, r)`
    have hF1 : F.natDegree = 1 := by
      have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hFi); omega
    set r : ℚ := -F.coeff 0 with hr
    have hFr : F = Polynomial.X - Polynomial.C r := by
      rw [hr, map_neg, sub_neg_eq_add]
      exact Polynomial.Monic.eq_X_add_C hFm hF1
    have hrn : r ^ (red inp).C.n = f.eval ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ) := by
      obtain ⟨q, hq⟩ := hFd
      have := congrArg (Polynomial.eval r) hq
      simp only [hFr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul] at this
      exact sub_eq_zero.1 this
    have hα : ((r : ℚ) : NF (resField (red inp) i)) ^ (red inp).C.n = (((f.eval ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)) : ℚ) : NF (resField (red inp) i)) := by
      rw [← Rat.cast_pow, hrn]
    have σ0 : NF (resField (red inp) i) →+* ℚ_[(primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf)] := σ
    obtain ⟨hR2, hp52, hx2, hy2, hL2⟩ := tdsHyps_compositum (resField (red inp) i) (red inp).C hSJ.1 f hf (gwOf f)
      (gwOf_bezout hSJ.1 hf) (x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) (nonWeierA_x0A hSJ.1 hf) (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) hpA ((r : ℚ) : NF (resField (red inp) i)) hα σ
    have hAK : ((r : ℚ) : NF (resField (red inp) i)) ^ ((red inp).C.baseChange (NF (resField (red inp) i))).n = (mapP (K := NF (resField (red inp) i)) f).eval ((((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℤ) : ℚ) : NF (resField (red inp) i)) := by
      have := eval_mapRingHom' (Rat.castHom (NF (resField (red inp) i))) f ((x0A (red inp).C f (exists_nonWeierA (red inp).C (S2_red hS).1 f hf)) : ℚ)
      rw [show ((red inp).C.baseChange (NF (resField (red inp) i))).n = (red inp).C.n from rfl, hα]
      simpa using this.symm
    haveI hfp2 : Fact (degOneOfσ (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) σ).p.Prime := hfp
    have hTD := torsion_iff_red_bK Risch.NumField.NF.isAlgebraic (F2 (resField (red inp) i)).toIrrCert ((red inp).C.baseChange (NF (resField (red inp) i)))
      (mapP (K := NF (resField (red inp) i)) f) hfKs (by rw [hdegK]; exact hgcd) (by rw [hdegK]; exact hg) _ hgwK _ _ hAK
      (degOneOfσ (primeRBS (resField (red inp) i) (resDivNF F2 Unit (red inp) i).2.1 (mapP (K := NF (resField (red inp) i)) f) (red inp).C (S2_red hS).1 f hf) σ) σ hR2 hp52 hx2 hy2 (fun d hd1 hdg => hL2 d hd1 (by rwa [hdegK] at hdg))
      B mc Bi mci (resDivNF F2 Unit (red inp) i).2.1 hsf (divMults (scaleOf ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) ((resDivNF F2 Unit (red inp) i).2.2.getD k default)) hm₁c hdeg₁ D₁ hD₁ Nk hNk1 hred
    exact hTD.2 htor

end Risch.AlgC.M2
