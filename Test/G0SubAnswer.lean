import Risch

/-!
# ADR 0010, stages S2 and S3: J4a, J4a′, J4, J3s, J3b, J6, J7, J9, J5, J10 against their signed-off texts

Each `example` is the statement as signed off (ADR 0010, Appendix A as at `ffc0bb4`), with the
draft's section variables made explicit, closed by the proved theorem (or, for J4a, the
definition). Generated from Appendix A's text (binders and types copied verbatim).
-/

namespace Risch.G0.Sub.TestAnswer

open Risch Risch.Run Risch.G0 Risch.G0.Sub
open scoped Differential

universe u

set_option linter.unusedVariables false

/-- J4a, part 1. `SubRealization.w_ne_zero`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true),
    R.w c ≠ 0 :=
  @Risch.G0.Sub.SubRealization.w_ne_zero

/-- J4a. `SubRealization.toRealization`. -/
noncomputable example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} (R : SubRealization inp C L)
    {c : ParamCert} (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true),
    Realization inp.T C (Scaled L (R.w c)) :=
  @Risch.G0.Sub.SubRealization.toRealization

/-- J4a′. `toRealization_ρ`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) (g : Lvl inp.m),
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) :=
  @Risch.G0.Sub.toRealization_ρ

/-- J4 (the answer correspondence). `rischSub_answer_iff`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L),
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOfS inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOfS inp c))) :=
  @Risch.G0.Sub.rischSub_answer_iff

/-- J3s (soundness). `rischSub_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L),
    (rischSubWith prod inp).Holds R :=
  @Risch.G0.Sub.rischSub_sound

/-- J3s′ `rischSub_hasElementaryIntegral` (F3, signed off 2026-11-10). -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) {c : ParamCert} {hc : checkParamS inp c = true}
    {hs : checkSrcS inp c = true} {ic : TowerIntegralCert inp.T (gOfS inp c)}
    {h : checkTowerIntegral inp.T (gOfS inp c) ic = true}
    (_he : rischSubWith prod inp = .answer c hc hs (.integral ic h)),
    HasElementaryIntegral L (R.srcVal inp.src.f) :=
  @Risch.G0.Sub.rischSub_hasElementaryIntegral

/-- J3b. `rischSub_unknown_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischSubWith prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (R : SubRealization inp C L),
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) :=
  @Risch.G0.Sub.rischSub_unknown_sound

/-- J6. `rischSub_ne_internal`. -/
example : ∀ (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubWith prod inp = .answer c hc hs r),
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) :=
  @Risch.G0.Sub.rischSub_ne_internal

/-- J7 (pass-through). `rischSubCore_answer`. -/
example : ∀ (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : SubInput → Option ParamCert) (inp : SubInput) (c : ParamCert)
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubCore solve prod inp = .answer c hc hs r),
    prod inp = some c ∧ r = solve inp.T (gOfS inp c) :=
  @Risch.G0.Sub.rischSubCore_answer

/-- J9. `rischSub_refused_iff`. -/
example : ∀ (prod : SubInput → Option ParamCert) (inp : SubInput),
    (rischSubWith prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSubWith prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = false) ∧
    (rischSubWith prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = true ∧ checkSrcS inp c = false) :=
  @Risch.G0.Sub.rischSub_refused_iff

/-- J5 (non-vacuity). `exists_subRealization`. -/
example : ∀ {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L) :=
  @Risch.G0.Sub.exists_subRealization

/-- J10. `rischSub_correct_logTower`. -/
example : ∀ (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (hp : prod inp = some c) (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : SubRealization inp C L),
      (rischSubWith prod inp).Holds R) ∧
    ∀ r, rischSubWith prod inp ≠ .answer c hc hs (.unknown r) :=
  @Risch.G0.Sub.rischSub_correct_logTower

end Risch.G0.Sub.TestAnswer
