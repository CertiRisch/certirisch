import Risch

/-!
# ADR 0009, stage S4: G4a, G4a′, G4, G3, G3′ (F3), G3b, G5, G6, G7, G9, G10 against their signed-off texts

Each `example` is the statement as signed off (ADR 0009, Appendix A as at `7038316`), with the
draft's section variables made explicit, closed by the proved theorem (or, for G4a, the
definition).
-/

namespace Risch.G0.TestAnswer

open Risch Risch.Run Risch.G0
open scoped Differential

universe u

/-- G4a `OrigRealization.toRealization`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (_hc : checkParam inp c = true) (_hs : checkSrc inp c = true),
    Realization inp.T C (Scaled L (R.w c)) :=
  @OrigRealization.toRealization

/-- G4a′ `toRealization_ρ`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) (g : Lvl inp.m),
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) :=
  @toRealization_ρ

/-- G4 `rischG0_answer_iff`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L),
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOf inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOf inp c))) :=
  @rischG0_answer_iff

/-- G3 `rischG0_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L), (rischG0With prod inp).Holds R :=
  @rischG0_sound

/-- G3′ `rischG0_hasElementaryIntegral` (F3, signed off 2026-11-10). -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) {c : ParamCert} {hc : checkParam inp c = true}
    {hs : checkSrc inp c = true} {ic : TowerIntegralCert inp.T (gOf inp c)}
    {h : checkTowerIntegral inp.T (gOf inp c) ic = true}
    (_he : rischG0With prod inp = .answer c hc hs (.integral ic h)),
    HasElementaryIntegral L (R.srcVal inp.src.f) :=
  @rischG0_hasElementaryIntegral

/-- G3b `rischG0_unknown_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (_h : rischG0With prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (_hno : ∀ q ∈ qs, ¬ q.Holds) (R : OrigRealization inp C L),
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) :=
  @rischG0_unknown_sound

/-- G5 `exists_origRealization`. -/
example : ∀ {inp : G0Input} {c : ParamCert} (_hc : checkParam inp c = true)
    (_hs : checkSrc inp c = true) (_hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L) :=
  @exists_origRealization

/-- G6 `rischG0_ne_internal`. -/
example : ∀ (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (_h : rischG0With prod inp = .answer c hc hs r),
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) :=
  @rischG0_ne_internal

/-- G7 `rischG0Core_answer`. -/
example : ∀ (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (_h : rischG0Core solve prod inp = .answer c hc hs r),
    prod inp = some c ∧ r = solve inp.T (gOf inp c) :=
  @rischG0Core_answer

/-- G9 `rischG0_refused_iff`. -/
example : ∀ (prod : G0Input → Option ParamCert) (inp : G0Input),
    (rischG0With prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0With prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = false) ∧
    (rischG0With prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = true ∧ checkSrc inp c = false) :=
  @rischG0_refused_iff

/-- G10 `rischG0_correct_logTower`. -/
example : ∀ (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (_hp : prod inp = some c) (_hT : inp.T.IsLogTower) (_hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : OrigRealization inp C L),
      (rischG0With prod inp).Holds R) ∧
    ∀ r, rischG0With prod inp ≠ .answer c hc hs (.unknown r) :=
  @rischG0_correct_logTower

end Risch.G0.TestAnswer
