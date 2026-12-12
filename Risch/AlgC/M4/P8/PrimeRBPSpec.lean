import Risch.AlgC.M4.P8.PrimeRBP
import Risch.AlgC.M4.P8.CompositumP
import Risch.AlgC.M4.P8.TorsExtPK
import Risch.AlgC.M4.P7.RunSpecP

/-!
# ADR 0062 P8-S3 `primeRBP_spec` (§2.29.2 step 5; §2.29.12)

`primeRBP` is a good prime of `Kᵢ`: it is prime, it is realized by some `σ : Kᵢ → ℚ_p`, and at **every** `σ` realizing
it, `RedHypP` holds for `C_K` and `supportPK … 0`, and P7-S1's torsion transfer holds over `Kᵢ` (`TorsTransferK`):
- **(A)**, a rational base point: P7's `primeTests_sound` and `torsion_iff_red_P_div` over `Kᵢ` directly;
- **(B)**, through the compositum (`exists_compositumP`, §2.29.12 (1)): `β` is the Hensel lift of the root that `nfAt`
  reads, `h` the factor of `φ` over `Kᵢ` with `h^σ(β) = 0`; `σ'` on `K' = Kᵢ[Y]/(h)` restricts to `σ` on `Kᵢ` and to
  `nfAt`'s embedding on `NF(φ)`, so the base rows (read at `nfAt`) hold at `(x_A, ι₂ gen)` over `K'` for the one prime
  `degOneOfσ p σ'`, and `torsion_iff_red_extK` applies.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M2 Risch.AlgC.M4.P7
  Risch.AlgC.M4.P6 Risch.NumField Risch.AlgC.M4.P2

/-- P7-S1's torsion transfer over `K` at `σ`. -/
def TorsTransferK {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) : Prop :=
  ∀ D : Risch.GC.K.Divisor C, degP C D = 0 → ∀ N : ℕ, 1 ≤ N →
    LinEqP C.n (redBivσ σ C.toPoly) (N • redDivσP σ C D) 0 →
    ((∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a)

/-- **The R-B prime is good** (P8-S3's conclusion). -/
def GoodPrimeK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (R : DegOnePrime (NF P)) : Prop :=
  ∃ hp : R.p.Prime,
    letI : Fact R.p.Prime := ⟨hp⟩
    (∃ σ : NF P →+* ℚ_[R.p], R.Realizes σ) ∧
      ∀ σ : NF P →+* ℚ_[R.p], R.Realizes σ →
        RedHypP R σ (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) ∧
          TorsTransferK (inp.C.baseChange (NF P)) R σ

section Aux

variable {K K' K'' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K'] [Field K''] [DecidableEq K''] [CharZero K'']

lemma curveMap_comp (f : K →+* K') (g : K' →+* K'') (C : Curve K) :
    curveMap g (curveMap f C) = curveMap (g.comp f) C := by
  unfold curveMap
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  apply CPolynomial.toPoly_injective
  simp only [Function.comp_apply, CPolynomial.toPoly_mapRingHom, Polynomial.map_map]

lemma redBivσ_curveMap {p : ℕ} [Fact p.Prime] (ι : K →+* K') (σ' : K' →+* ℚ_[p]) (C : Curve K) :
    redBivσ σ' (curveMap ι C).toPoly = redBivσ (σ'.comp ι) C.toPoly := by
  ext i j
  rw [coeff_coeff_redBivσ, coeff_coeff_redBivσ, toPoly_curveMap, coeff_map, coe_mapRingHom, coeff_map]
  rfl

lemma redPolyσ_map {p : ℕ} [Fact p.Prime] (ι : K →+* K') (σ' : K' →+* ℚ_[p]) (q : K[X]) :
    redPolyσ σ' (q.map ι) = redPolyσ (σ'.comp ι) q := by
  unfold redPolyσ toKKσ embσ
  rw [Polynomial.map_map, RingHom.comp_assoc]

end Aux

/-- An embedding of `NF P` into `ℚ_p` is determined by `gen`. -/
lemma eq_nfSigma (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {p : ℕ} [Fact p.Prime]
    (τ : NF P →+* ℚ_[p]) (ρ : ℚ_[p]) (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval ρ = 0) (hg : τ NF.gen = ρ) :
    τ = nfSigma P ρ hρ := by
  have h : τ.comp (NF.equivAdjoinRoot P).symm.toRingHom =
      AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) ρ (by rwa [eval₂_eq_eval_map]) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) ?_
    rw [AdjoinRoot.lift_root, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← equivAdjoinRoot_gen, RingEquiv.symm_apply_apply, hg]
  ext x
  rw [nfSigma, RingHom.comp_apply, ← h, RingHom.comp_apply]
  simp

section A

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

/-- **(A): at a rational base point.** -/
theorem primeRBA_spec [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]
    (hC : ClassP inp.C) (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true)
    (hex : ∃ B, primeTestsP ((degOnePrimeNF P).find B 1) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) = true) :
    GoodPrimeK F P S₀ inp (primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) hex) := by
  have hp : (primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) hex).p.Prime := (degOnePrimeNF P).prime _ 1
  refine ⟨hp, ?_⟩
  letI : Fact (primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) hex).p.Prime := ⟨hp⟩
  refine ⟨(degOnePrimeNF P).realizes _ 1, fun σ hR => ?_⟩
  obtain ⟨hA, hsep, hW⟩ := ptTest_bc P inp x₀ y₀ hpt
  obtain ⟨-, -, hfy, -⟩ := ptTestQ_sound inp.C x₀ y₀ hpt
  have hfy' : evalAt (derivative (inp.C.baseChange (NF P)).toPoly) (x₀ : NF P) (y₀ : NF P) ≠ 0 := by
    rw [← eq_ratCast (algebraMap ℚ (NF P)) x₀, ← eq_ratCast (algebraMap ℚ (NF P)) y₀, baseChange_eq_curveMap,
      toPoly_curveMap, derivative_map, evalAt_map]
    exact (_root_.map_ne_zero _).2 hfy
  have hpass := primeP_passes (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) _ _ hex
  obtain ⟨hRH, ⟨hp2, hint, hgood, hxA, hyA, hchart, -⟩, hfib⟩ :=
    primeTests_sound _ hR _ (classPShape_bc (NF P) hC.1) (topSep_bc (NF P) hC.2.1) _ _ _ hA hpass
  have hint' : ∀ i j, ‖σ (((inp.C.baseChange (NF P)).toPoly.coeff i).coeff j)‖ ≤ 1 :=
    fun i j => (hR.isInt_iff _).1 (hint i j)
  have hx' := (hR.isInt_iff _).1 hxA
  refine ⟨hRH, fun D hdD N hN hred => torsion_iff_red_P_div _ (classPShape_bc (NF P) hC.1) (topSep_bc (NF P) hC.2.1)
    (smoothProjP_bc P inp hC) _ σ hR hp2 hint hgood hRH.topSep _ _ hA hxA hyA hsep hchart
    (hdet_of_tests _ _ _ _ _ hA hfy' hpass) ?_ D hdD N hN hred⟩
  rw [← redPolyσ_fibre σ _ _ hint' hx']
  exact hfib

end A

section B

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

/-- **(B): a prime passing `primeTestsRBP` is good** (through the compositum, §2.29.12 (1)). -/
theorem good_of_primeTestsRBP [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]
    (hC : ClassP inp.C) (Pφ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pφ.poly)]
    (x : ℚ) (hAφ : evalAt (curveK Pφ inp.C).toPoly (x : NF Pφ) NF.gen = 0)
    (hsepφ : (fibre (curveK Pφ inp.C) (x : NF Pφ)).Separable)
    (hfyφ : evalAt (derivative (curveK Pφ inp.C).toPoly) (x : NF Pφ) NF.gen ≠ 0)
    (R : DegOnePrime (NF P)) (hpR : R.p.Prime)
    (hreal : letI : Fact R.p.Prime := ⟨hpR⟩; ∃ σ : NF P →+* ℚ_[R.p], R.Realizes σ)
    (hpass : primeTestsRBP R inp.C (supportPK F P S₀ inp 0) Pφ x = true) :
    GoodPrimeK F P S₀ inp R := by
  classical
  refine ⟨hpR, ?_⟩
  letI : Fact R.p.Prime := ⟨hpR⟩
  refine ⟨hreal, fun σ hR => ?_⟩
  unfold primeTestsRBP at hpass
  simp only [Bool.and_eq_true] at hpass
  obtain ⟨⟨hsupp, hdeg⟩, hbase⟩ := hpass
  obtain ⟨hRH, hp2, -, hint, hgood⟩ := suppTests_sound R hR _ (classPShape_bc (NF P) hC.1) (topSep_bc (NF P) hC.2.1)
    _ hsupp
  refine ⟨hRH, fun D hdD N hN hred => ?_⟩
  -- `β`: the Hensel lift of the root `nfAt Pφ p` reads
  obtain ⟨ρ, hρ, hρr⟩ := nf_hensel_root Pφ hdeg
  -- the compositum: `h` is `φ`'s factor over `Kᵢ` with `h^σ(β) = 0`
  obtain ⟨P', hP', ι₁, ι₂, σ', hσ1, hσ2⟩ := exists_compositumP P Pφ R.p σ (ρ : ℚ_[R.p]) hρ
  haveI : Fact (nfAt Pφ R.p).p.Prime := ‹Fact R.p.Prime›
  haveI : Fact (degOneOfσ R.p σ').p.Prime := ‹Fact R.p.Prime›
  subst hσ1
  -- `σ' ∘ ι₂` is `nfAt`'s embedding: one prime of `K'` over `R` and over `nfAt Pφ p`
  have hσφ : σ'.comp ι₂ = nfSigma Pφ (ρ : ℚ_[R.p]) hρ := eq_nfSigma Pφ _ _ hρ (by rw [RingHom.comp_apply, hσ2])
  have hRφ : (nfAt Pφ R.p).Realizes (σ'.comp ι₂) := by rw [hσφ]; exact nfSigma_realizes Pφ hdeg ρ hρ hρr
  have hR'' : (degOneOfσ R.p σ').Realizes σ' := degOneOfσ_realizes R.p σ'
  -- the base rows over `NF(φ)`
  simp only [baseTestP, Bool.and_eq_true] at hbase
  obtain ⟨⟨⟨⟨hxφ, hyφ⟩, hchφ⟩, hdetφ⟩, hfibφ⟩ := hbase
  rw [evalK_eq, bivL_csD, bivL_csC] at hchφ
  rw [taylorPK_eq _ _ _ hAφ hfyφ] at hdetφ
  have hsepr := sepTest_sound (nfAt Pφ R.p) hRφ _ hfibφ
  rw [toPoly_fibK] at hsepr
  -- the curve over `K'`
  have hcurve : curveMap ι₁ (inp.C.baseChange (NF P)) = curveMap ι₂ (curveK Pφ inp.C) := by
    rw [baseChange_eq_curveMap, curveMap_comp, curveMap_comp,
      RingHom.ext_rat (ι₁.comp (algebraMap ℚ (NF P))) (ι₂.comp (algebraMap ℚ (NF Pφ)))]
  have hcg : curveMap ι₁ (inp.C.baseChange (NF P)) = curveMap (ι₁.comp (algebraMap ℚ (NF P))) inp.C := by
    rw [baseChange_eq_curveMap, curveMap_comp]
  haveI : Fact (Irreducible (curveMap ι₁ (inp.C.baseChange (NF P))).toPolyK) :=
    ⟨by rw [hcg]; exact irreducible_curveMap _ inp.C hC⟩
  have hsm' : SmoothProjP (curveMap ι₁ (inp.C.baseChange (NF P))).n
      ((curveMap ι₁ (inp.C.baseChange (NF P))).toPoly.map (mapRingHom (algebraMap (NF P') (AlgebraicClosure (NF P'))))) := by
    rw [hcg]; exact smoothProjP_curveMap _ inp.C hC
  -- transport of `p`-integrality and units along `ι₂`
  have tInt : ∀ a : NF Pφ, pIntK (nfAt Pφ R.p) a = true → pIntK (degOneOfσ R.p σ') (ι₂ a) = true := fun a ha =>
    (hR''.isInt_iff _).2 (by have := (hRφ.isInt_iff a).1 ha; exact this)
  have tUnit : ∀ a : NF Pφ, pUnitK (nfAt Pφ R.p) a = true → pUnitK (degOneOfσ R.p σ') (ι₂ a) = true := fun a ha => by
    refine pUnitK_of_normσ (degOneOfσ R.p σ') hR'' _ ?_
    have h1 := norm_eq_one_of_pUnitσ (nfAt Pφ R.p) hRφ a ha
    exact (norm_embσ (σ'.comp ι₂) a).symm.trans h1
  have hint'' : ∀ i j, ‖σ' (((curveMap ι₁ (inp.C.baseChange (NF P))).toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => by
    rw [toPoly_curveMap, coeff_map, coe_mapRingHom, coeff_map]
    exact (hR.isInt_iff _).1 (hint i j)
  have hx'' : ‖σ' (ι₂ (x : NF Pφ))‖ ≤ 1 := by have := (hRφ.isInt_iff _).1 hxφ; exact this
  have hgood' : SmoothProjP (inp.C.baseChange (NF P)).n (redBivσ σ' (curveMap ι₁ (inp.C.baseChange (NF P))).toPoly) := by
    rw [redBivσ_curveMap]; exact hgood
  have hsepb' : (topF (inp.C.baseChange (NF P)).n
      (redBivσ σ' (curveMap ι₁ (inp.C.baseChange (NF P))).toPoly)).Separable := by
    rw [redBivσ_curveMap]; exact hRH.topSep
  have hA' : evalAt (curveMap ι₁ (inp.C.baseChange (NF P))).toPoly (ι₂ (x : NF Pφ)) (ι₂ NF.gen) = 0 := by
    rw [hcurve, toPoly_curveMap, evalAt_map, hAφ, map_zero]
  have hsep' : (fibre (curveMap ι₁ (inp.C.baseChange (NF P))) (ι₂ (x : NF Pφ))).Separable := by
    rw [hcurve, fibre_map]; exact hsepφ.map
  have hchart : pUnitK (degOneOfσ R.p σ')
      (evalAt (derivative (curveMap ι₁ (inp.C.baseChange (NF P))).toPoly) (ι₂ (x : NF Pφ)) (ι₂ NF.gen)) = true := by
    rw [hcurve, toPoly_curveMap, derivative_map, evalAt_map]; exact tUnit _ hchφ
  have hdet : pUnitK (degOneOfσ R.p σ') (detK (taylorP (curveMap ι₁ (inp.C.baseChange (NF P))) (ι₂ (x : NF Pφ))
      (ι₂ NF.gen) (((inp.C.baseChange (NF P)).n - 1) * ((inp.C.baseChange (NF P)).n - 2) / 2))) = true := by
    rw [hcurve, taylorP_map ι₂ _ _ _ hAφ hfyφ, detK_map]; exact tUnit _ hdetφ
  have hfibp : ((redBivσ σ' (curveMap ι₁ (inp.C.baseChange (NF P))).toPoly).map
      (evalRingHom (Risch.JacK.rd (embσ σ' (ι₂ (x : NF Pφ)))))).Separable := by
    rw [← redPolyσ_fibre σ' _ _ hint'' hx'', hcurve, fibre_map, redPolyσ_map]
    exact hsepr
  exact torsion_iff_red_extK (degOnePrimeNF P') ι₁ (inp.C.baseChange (NF P)) (classPShape_bc (NF P) hC.1)
    (topSep_bc (NF P) hC.2.1) (smoothProjP_bc P inp hC) hsm' (degOneOfσ R.p σ') σ' hR'' hp2
    (fun i j => (hR''.isInt_iff _).2 (hint'' i j)) hgood' hsepb' (ι₂ (x : NF Pφ)) (ι₂ NF.gen) hA' (tInt _ hxφ)
    (tInt _ hyφ) hsep' hchart hdet hfibp D hdD N hN hred

end B

/-- **P8-S3 `primeRBP_spec`.** `primeRBP` is a good prime of `Kᵢ` (`GoodPrimeK`): prime, realized, and at every
realizing `σ`, `RedHypP` for `C_K` and `supportPK … 0` and P7-S1's torsion transfer over `Kᵢ`. -/
theorem primeRBP_spec (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (hC : ClassP inp.C) :
    GoodPrimeK F P S₀ inp (primeRBP F P S₀ inp hC) := by
  unfold primeRBP
  split
  · rename_i x₀ y₀ hA
    exact primeRBA_spec F P S₀ inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA) _
  · split_ifs with h1
    · exact primeRBA_spec F P S₀ inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1) _
    · haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      obtain ⟨hfm, hfd⟩ := fibre_monic_deg inp.C (xAPx inp.C hC)
      have hn3 : 3 ≤ inp.C.n := hC.1.1
      have hfib0 : fibK inp.C (xAPx inp.C hC) ≠ 0 := fun h =>
        hfm.ne_zero (by rw [← toPoly_fibK, h, CPolynomial.toPoly_zero])
      have hne := factorQ_ne_nil _ hfib0 (by rw [toPoly_fibK, hfd]; omega)
      have hmem := baseFactorP_mem inp.C _ hne
      have hx := nonWeier_ext inp.C _ (xAP_nonWeier inp.C hC) h1
      obtain ⟨hA, hsep, hfy, -⟩ := extTestP_sound inp.C _ _ hfib0 hmem (fibSepQ_sound _ _ hx.1)
        (xAP_ext_cond inp.C hC h1).1 (xAP_ext_cond inp.C hC h1).2 hx.2
      exact good_of_primeTestsRBP F P S₀ inp hC _ (xAPx inp.C hC) hA hsep hfy _ ((degOnePrimeNF P).prime _ 1)
        ((degOnePrimeNF P).realizes _ 1) (Nat.find_spec (primeRBB_exists F P S₀ inp hC h1))

end Risch.AlgC.M4.P8
