import Risch.HypK.Run

/-!
# ADR 0015: M7 (realizations over `K` exist, for every embedding) and M8 (consistency)

Statements verbatim from ADR 0015's Appendix A (signed off 2026-11-10, draft v2). M7's proof, and
its `agree` step `rhoS_ofQ`, are the independent review's (`~/scratch/review-adr15/probe/M1.lean`,
`exists_hypRealizationK'`, and `Keys.lean`), adopted with attribution: ADR 0011's H10 gives a
realization `R`, and `evK := R.psi ∘ ρS C σ`.
-/

universe u

namespace Risch.HypK

open Risch Risch.G0 Risch.G0K Risch.Hyp Polynomial
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- M7's `agree` (review): `ρS σ ∘ ofQ = iota`, both ring homs `ℚ(x) → C(X)` with `x ↦ X`. -/
theorem rhoS_ofQ (C : Type) [Field C] [CharZero C] (σ : K →+* C) (g : Lvl 0) :
    ρS C σ (ofQ g) = iota g := by
  have key : (ratFuncMap σ).comp (ratFuncMap (algebraMap ℚ K)) =
      (RatFunc.liftRingHom ((algebraMap C[X] (RatFunc C)).comp
        (Polynomial.mapRingHom (algebraMap ℚ C))) (fun p hp => by
          simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.coe_comp,
            Function.comp_apply, coe_mapRingHom] at hp ⊢
          rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective C)]
          exact (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hp)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
    apply Polynomial.ringHom_ext
    · intro a
      rw [← RingHom.comp_apply _ Polynomial.C, ← RingHom.comp_apply _ Polynomial.C]
      exact RingHom.congr_fun (Subsingleton.elim _ _) a
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, ratFuncMap_X]
      conv_rhs => rw [← RatFunc.algebraMap_X, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) X),
        ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
      simp
  have := RingHom.congr_fun key (toR0 g)
  simpa [ρS, toRK_ofQ, iota] using this

/-- **M7 (non-vacuity), for every embedding.** A checked curve has a realization over `K` for every
embedding `σ : K →+* C`. *Proof: the review's, by the `psi` route: H10 gives `R`;
`evK := R.psi.comp (ρS C σ)`; `agree` from `rhoS_ofQ` and `R.ev_eq`; the constants from
`toRK_const`, `ratFuncMap_C`, `psi_C`.* -/
theorem exists_hypRealizationK [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypCert}
    (hc : checkCurve inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (R : HypRealizationK K inp C L), ∀ k : K, R.evK (LvlK.const k) = algebraMap C L (σ k) := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ := exists_hypRealization hc C
  refine ⟨L, i1, i2, i3, { R with
    evK := R.psi.comp (ρS C σ)
    agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ, R.ev_eq] }, fun k => ?_⟩
  change R.psi (ρS C σ (LvlK.const k)) = _
  rw [← R.psi_C]
  congr 1
  rw [ρS, RingHom.comp_apply, toRK_const, ratFuncMap_C]

/-- **M8 (consistency with stage 2a and ADR 0013's `notElementaryLog`).** A checked certificate
over `K` never coexists with a fully checked stage-2a inconsistency vector, nor with a checked
`notElementaryLog` pair. *Proof: a realization over `AlgebraicClosure ℚ` with `σ` from
`IsAlgClosed.lift` (M7); M3 gives an elementary integral of the source; H8's `notElementary`
branch (`not_anyConstants_B`), or ADR 0013's G7 conjunct 4, gives its negation.* -/
theorem checkLogK_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : HypLogCertK K}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLogK inp c = true) :
    (∀ c₂ : HypCert, ∀ lam, c₂.lin = .incons lam →
      ¬ (checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
        checkLin inp c₂ = true)) ∧
    (∀ (cL : HypLogCert) (c₂ : HypCert), (∃ lam, c₂.lin = .incons lam) →
      ¬ (checkCurve inp cL.toCert && checkSrcH inp && checkRem inp cL c₂ = true)) := by
  have h' := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨hc, hs⟩, -⟩ := h'
  let σ : K →+* AlgebraicClosure ℚ :=
    (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨L, _, _, _, R, -⟩ := exists_hypRealizationK hc (AlgebraicClosure ℚ) σ
  have hE := (checkLogK_sound h R).anyConstants
  refine ⟨fun c₂ lam hl h₂ => ?_, fun cL c₂ ⟨lam, hl⟩ h₂ => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h₂
    obtain ⟨⟨⟨⟨hc₂, -⟩, hfin⟩, hinf⟩, hlin⟩ := h₂
    rw [R.srcVal_eq hc hs] at hE
    exact not_anyConstants_B hc₂ hfin hinf hlin hl R.toHypRealization
      ((hasElementaryIntegral_odd_iff hc R.toHypRealization).2.mp hE)
  · exact (checkRem_sound h₂ hl R.toHypRealization).2.2.2 hE

end Risch.HypK
