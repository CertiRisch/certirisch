import Risch.AlgC.M4.P8.RbOutP
import Risch.AlgC.M4.P8.RbBranchTotP
import Risch.AlgC.M4.P8.SupportPKPrec
import Risch.AlgC.M4.P8.TorsionPK
import Risch.AlgC.M4.P8.BasesK
import Risch.AlgC.M4.P7.TorsionP
import Risch.AlgC.M4.P7.GoodSmP
import Risch.AlgC.M4.P6.RedHyp
import Risch.AlgC.M4.P6.RedDegP
import Risch.AlgC.M4.P6.PrinSpecP

/-!
# ADR 0062 P8-S4 (part): a `notPrin` factor gives no elementary integral (M3's `rb_notPrin_core3` on P)

If the integrand has an elementary integral, then for every coordinate `k` of factor `i`, `Δₖ` is torsion
(`torsion_of_elementary_PK`), hence so is `D₁ = Δₖ/gₖ`. So `deg D₁ = 0` (`degP_principal_redHyp`, at the R-B prime of
`primeRBP_spec`), which is `degWK` (`redDivσP_deg`), and `rbFactorP`'s degree test passes. At the R-B prime,
`ordRedP`'s `Nₖ` gives the reduction equation (`ordRedP_sound`), and `TorsTransferK` makes `Nₖ·D₁` principal, hence
`N·D₁` (`Nₖ ∣ N`). Its divisor is `supportPK`'s at any precision (`supportPK_prec`), and the precision passes
`precPP` (`precPP_supportPK`), so `prinOfP` answers (`prinOfP_complete`). Either way `notPrin` is impossible.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField

/-- A principal divisor has degree `0`, at a prime with `RedHypP`. -/
lemma degP_principal_redHyp {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hσ : R.Realizes σ)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (s : Risch.GC.K.WSuppK K W) (h : RedHypP R σ C s) (D : Risch.GC.K.Divisor C) (a : FF C)
    (ha : Risch.GC.K.PrincipalRel C D 0 a) : degP C D = 0 := by
  have hint' : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hσ.isInt_iff _).1 (h.intF i j)
  exact degP_principal C σ hC hsq hsm (smoothProjP_𝕂 σ C hC hint' h.good) hint'
    (smoothCp_of_goodRed σ C hC hint' h.good) (smoothCp_atInf σ C hC hsq hint' h.good h.topSep) D a ha

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **A `notPrin` factor: no elementary integral.** -/
theorem rb_notPrinP (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) (i : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] (hnp : rbFactorP inp hC i = .notPrin) (R : AlgReal inp Ck L) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  haveI hfK := fact_irr_bc (resFieldP inp i) inp hC
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hCK : ClassPShape (inp.C.baseChange (NF (resFieldP inp i))) := classPShape_bc _ hCs
  have hsqK := topSep_bc (NF (resFieldP inp i)) hsq
  have hsmK := smoothProjP_bc (resFieldP inp i) inp hC
  have hsF := suppFacts_supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC 0
  obtain ⟨hp, ⟨σ, hσ⟩, hgood⟩ := primeRBP_spec F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC
  haveI : Fact (primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC).p.Prime := ⟨hp⟩
  obtain ⟨hRH, hTT⟩ := hgood σ hσ
  have hlen := resDivPK_length F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
  have hs := resDivPK_s F2.factorSystemNF Risch.GC.K.irrQZ inp i 0
  intro hel
  -- every coordinate: `D₁`, its degree, its torsion
  have key : ∀ k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length,
      ∃ D₁ : Risch.GC.K.Divisor (inp.C.baseChange (NF (resFieldP inp i))),
        ⇑D₁ = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
          (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp 0)
          (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) ∧
        Risch.GC.K.checkMults (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp 0)
          (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) = true ∧
        degWK (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp 0)
          (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) = 0 ∧
        degP (inp.C.baseChange (NF (resFieldP inp i))) D₁ = 0 ∧
        ∃ k' : ℕ, 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resFieldP inp i))) (k' • D₁) 0 a := by
    intro k hk
    have hk' : k < ((resFactorsP inp).getD i 0).natDegree := by rw [← hlen]; exact hk
    have hm := resDivPK_checkMults F2.factorSystemNF Risch.GC.K.irrQZ inp i 0 k hk'
    rw [hs] at hm
    have hm₁ := checkMults_divMults _ _ (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) hm
    obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ _ _ hsF hm
    obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ _ _ hsF hm₁
    have hgD : (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) • D₁ = D := by
      ext Q
      rw [Finsupp.smul_apply, congrFun hD Q, congrFun hD₁ Q, nsmul_eq_mul, ← Risch.GC.K.wdivFun_scaleM]
      congr 1
      exact scaleM_divMults _
    obtain ⟨M, hM, a, ha⟩ := torsion_of_elementary_PK F2.factorSystemNF Risch.GC.K.irrQZ inp hC hd 0 i R hel k hk'
      D (by rw [hs]; exact hD)
    have htor : ∃ k' : ℕ, 1 ≤ k' ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resFieldP inp i))) (k' • D₁) 0 a :=
      ⟨M * scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default),
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (scaleOf_pos _).ne'), a, by rw [mul_nsmul', hgD]; exact ha⟩
    obtain ⟨k₀, hk₀, a₀, ha₀⟩ := htor
    have hdegP : degP (inp.C.baseChange (NF (resFieldP inp i))) D₁ = 0 := by
      have h0 := degP_principal_redHyp _ hσ _ hCK hsqK hsmK _ hRH _ a₀ ha₀
      rw [← natCast_zsmul, degP_zsmul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (by exact_mod_cast (show k₀ ≠ 0 by omega))
      · exact h
    have hdegW := redDivσP_deg (primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC) (σ₀ := σ)
      (inp.C.baseChange (NF (resFieldP inp i))) hCK hsqK hsmK _ _ _ _ _ _ hsF hm₁ D₁ (fun v => congrFun hD₁ v)
    rw [degK3_redDivσP_eq _ _ σ hCK hsqK hsmK, hdegP] at hdegW
    exact ⟨D₁, hD₁, hm₁, hdegW.symm, hdegP, k₀, hk₀, a₀, ha₀⟩
  rcases rbFactorP_notPrin inp hC i hnp with ⟨k, hk, hne⟩ | ⟨N, prec, hN1, hords, k, hk, hnone⟩
  · obtain ⟨-, -, -, hdeg, -⟩ := key k hk
    rw [hs] at hne
    exact hne hdeg
  · obtain ⟨D₁, hD₁, hm₁, hdeg, hdegP, htor⟩ := key k hk
    obtain ⟨Nk, hNk, hNkN, hprec⟩ := hords k hk
    rw [hs] at hNk
    obtain ⟨hNk1, hred⟩ := ordRedP_sound _ hσ _ _ _ _ _ _ hCK hsqK hsmK hsF _ hm₁ hdeg hRH _ Nk hNk D₁ hD₁
    obtain ⟨b, hb⟩ := (hTT D₁ hdegP Nk hNk1 hred).2 htor
    obtain ⟨c, hc⟩ := hNkN
    have hND : Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resFieldP inp i))) (N • D₁) 0 (b ^ c) := by
      rw [hc, mul_comm, mul_nsmul']; exact principalRel_nsmul hb c
    have hsF' := suppFacts_supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec
    have hn2 : 2 ≤ (inp.C.baseChange (NF (resFieldP inp i))).n := by have := hCK.1; omega
    have hctx : CtxP _ (inp.C.baseChange (NF (resFieldP inp i))) _ _ _ _
        (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec) :=
      ⟨hsF', hCK, hsqK, hsmK, basisFacts_powP _ hCK.2.1 hn2, span_powP _ hCK.2.1 hn2 hsmK,
        basisFacts_powP _ (atInf_low_length _) hn2⟩
    obtain ⟨hw, hcm⟩ := supportPK_prec F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec
      (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
        ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)))
    have hsome := prinOfP_complete hctx _ (hcm (Risch.GC.K.checkMults_scaleM _ hm₁))
      (precPP_supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec _ hprec)
      ⟨N • D₁, b ^ c, by
        funext Q
        rw [hw, Finsupp.smul_apply, congrFun hD₁ Q, nsmul_eq_mul]
        exact (Risch.GC.K.wdivFun_scaleM _ _ _ _ Q).symm, hND⟩
    rw [hnone] at hsome
    exact Bool.false_ne_true hsome

end Risch.AlgC.M4.P8
