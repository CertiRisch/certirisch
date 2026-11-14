import Risch.Jac.V8
import Risch.Tor.Run

/-!
# Infinite order, no elementary integral, soundness (ADR 0023 V9–V12, V15, V16; stage J5i)

* V9 `checkJac_infinite_order`: `N·D` principal would make `N·(E − B)` principal (V4), against V8;
* V10 `checkJac_not_elementary`: V5 (Trager) with ADR 0020's `sigmaQF`, then V9;
* V11 `rischJac_sound`, V12 `rischJac_base`, V15 `checkJac_consistent`, V16
  `exists_realization_jac`: as ADR 0020's U7, U8, U10, U11.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Statements

open Classical

/-- **V9 (infinite order).** For a checked certificate, `N·D` is never principal, `N ≥ 1`. -/
theorem checkJac_infinite_order {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  rintro ⟨w, hw⟩
  set hcc := checkCurve_of_checkJac h
  have hND : Prin hcc R ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := ⟨w, hw⟩
  have hch : Prin hcc R ((c.jp.m : ℤ) • mpDiv σ (resDiv inp.P c.res) -
      (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) := chain_div h R σ
  have hEB : Prin hcc R ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) :=
    prin_congr hcc R (by rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm]; abel)
      (prin_sub hcc R (prin_zsmul hcc R hND c.jp.m) (prin_zsmul hcc R hch N))
  obtain ⟨w', hw'⟩ := hEB
  exact divisor_facts h R σ N hN ⟨w', hw'⟩

/-- **V10 (no elementary integral).** -/
theorem checkJac_not_elementary {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro he
  have hres : checkRes inp c.res = true := by
    simp only [checkJac, Bool.and_eq_true] at h; exact h.1
  have hres' := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hres'
  have := QF.fact_not_isSquare hres'.1.2
  let σ : QF c.res.d →+* C := (sigmaQF c.res.d C).toRingHom
  obtain ⟨M, w, hM, hw⟩ := trager_step_odd hres R σ he
  exact checkJac_infinite_order h R σ M hM ⟨w, hw⟩

/-- **V11 (soundness).** Every answer holds in every realization over `K`, for every producer. -/
theorem rischJac_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischJac prodA prodL prodK prodT prodR b inp).Holds R := by
  unfold rischJac
  split
  · split
    · trivial
    · split
      · split
        · split
          · trivial
          · split
            · trivial
            · split
              · next c' hc' => exact ⟨checkSrcH_hasGen (by
                  simp only [checkJac, checkRes, Bool.and_eq_true] at hc'
                  exact hc'.1.1.1.1.2), checkJac_not_elementary hc' R.toHypRealization⟩
              · trivial
        · trivial
      · trivial
  · exact rischTor_sound prodA prodL prodK prodT inp R

/-- **V12 (the base answers are kept).** -/
theorem rischJac_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds)
    (inp : HypInput) {r : TorResult K inp} (hr : rischTor prodA prodL prodK prodT inp = r)
    (hnr : ∀ a b c t, r ≠ .refused a b c t) :
    rischJac prodA prodL prodK prodT prodR b inp = .base r := by
  unfold rischJac
  rw [hr]
  cases r with
  | refused a b c' t => exact absurd rfl (hnr a b c' t)
  | _ => rfl

/-- **V15 (consistency).** A checked certificate never coexists with a checked `integralLogK`
certificate (ADR 0015). Stage 2a's and ADR 0013's `integral` answers are excluded through V11's
soundness instead, as for ADR 0020's U10 (v2, N-4: the docstring now says what the statement takes). -/
theorem checkJac_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  have hK' := hK
  simp only [Bool.and_eq_true] at hK'
  obtain ⟨⟨hcK, -⟩, -⟩ := hK'
  let σ : K →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨L, _, _, _, R, -⟩ := exists_hypRealizationK hcK (AlgebraicClosure ℚ) σ
  exact checkJac_not_elementary h R.toHypRealization (checkLogK_sound hK R).anyConstants

/-- **V16 (non-vacuity).** Realizations exist (ADR 0015's `exists_hypRealizationK`, reused). -/
theorem exists_realization_jac [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  obtain ⟨L, i1, i2, i3, R, -⟩ := exists_hypRealizationK (checkCurve_of_checkJac h) C σ
  exact ⟨L, i1, i2, i3, ⟨R⟩⟩

end Statements

end Risch.Jac
