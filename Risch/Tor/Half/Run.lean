import Risch.Tor.Half.Realize

/-!
# ADR 0020 milestone 2 (route S), U16–U20: the run `rischTorH`

As milestone 1's U7–U11 (`Risch/Tor/Run.lean`), with `rischTor` in place of `rischHypK` and the
halved check in place of `checkTor`. Statement texts: Appendix C (signed off as draft v2b,
2026-11-21), verbatim.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Statements

open Classical in
/-- **U16 (soundness).** Every answer holds in every realization over `K`, for every producer. -/
theorem rischTorH_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischTorH prodA prodL prodK prodT prodH inp).Holds R := by
  unfold rischTorH
  split
  · split
    · trivial
    · split
      · next hH =>
        have hH' := hH
        simp only [checkHalf, checkHalve, Bool.and_eq_true] at hH'
        exact ⟨checkSrcH_hasGen hH'.1.2.1.1.1, checkHalf_not_elementary hH R.toHypRealization⟩
      · trivial
  · exact rischTor_sound prodA prodL prodK prodT inp R

/-- **U17 (the base answers are kept).** -/
theorem rischTorH_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hnr : ∀ a b c d, r ≠ .refused a b c d) :
    rischTorH prodA prodL prodK prodT prodH inp = .base r := by
  unfold rischTorH
  rw [hr]
  cases r with
  | refused a b c' d => exact absurd rfl (hnr a b c' d)
  | _ => rfl

/-- **U18 (refusals).** The halved step refuses exactly when there is no certificate, or its
check fails. -/
theorem rischTorH_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    {a b c d} (hr : rischTor prodA prodL prodK prodT inp = .refused a b c d) :
    (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .noCertificate ↔
      prodH inp = none) ∧
    (∀ t, prodH inp = some t →
      (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .checkFails ↔
        checkHalf inp t = false)) := by
  unfold rischTorH
  rw [hr]
  dsimp only
  constructor
  · rcases prodH inp with _ | t
    · simp
    · dsimp only; split_ifs <;> simp
  · intro t ht
    rw [ht]; dsimp only
    split_ifs with h1 <;> simp [h1]

/-- **U19 (consistency).** A checked halved certificate never coexists with a checked `integral`
answer of stage 2a, ADR 0013 or ADR 0015 on the quartic (`K = ℚ(√d')`), in a realization. -/
theorem checkHalf_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  have hK' := hK
  simp only [Bool.and_eq_true] at hK'
  obtain ⟨⟨hcK, -⟩, -⟩ := hK'
  let σ : K →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨L, _, _, _, R, -⟩ := exists_hypRealizationK hcK (AlgebraicClosure ℚ) σ
  exact checkHalf_not_elementary h R.toHypRealization (checkLogK_sound hK R).anyConstants

/-- **U20 (non-vacuity).** Realizations over `K` of the quartic exist for a checked halved
certificate (ADR 0015's `exists_hypRealizationK`, through the certificate's curve part). -/
theorem exists_realization_torH [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  have hc : checkCurve inp c.curve = true := by
    simp only [checkHalf, Bool.and_eq_true] at h; exact h.1.1
  obtain ⟨L, i1, i2, i3, R, -⟩ := exists_hypRealizationK hc C σ
  exact ⟨L, i1, i2, i3, ⟨R⟩⟩

end Statements

end Risch.Tor
