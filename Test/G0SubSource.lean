import Risch

/-!
# ADR 0010, stage S1: J1, J2, J3, J8 against their signed-off texts

Each `example` is the statement as signed off (ADR 0010, Appendix A as at `ffc0bb4`), with the
draft's section variables made explicit, closed by the proved theorem.
-/

namespace Risch.G0.Sub.TestSource

open Risch Risch.G0 Risch.G0.Sub
open scoped Differential

universe u

/-- J1 `checkParamS_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} {c : ParamCert} (_hc : checkParamS inp c = true)
    (R : SubRealization inp C L),
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.ρ (from0 inp.m (Tower.base.D c.X)) * (R.ρ (from0 inp.m (Lvl.x 0)))′ =
        (R.ev (Lvl.x 0))′ :=
  @Risch.G0.Sub.checkParamS_sound

/-- J2 `toTS_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} {c : ParamCert} (_hc : checkParamS inp c = true)
    (R : SubRealization inp C L) {e : XYExpr} {v : Lvl inp.m}
    (_he : toTS inp.kind c inp.m e = some v), R.ρ v = R.srcVal e :=
  @Risch.G0.Sub.toTS_sound

/-- J3 `checkSrcS_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : SubInput} {c : ParamCert} (_hc : checkParamS inp c = true)
    (_hs : checkSrcS inp c = true) (R : SubRealization inp C L),
    R.ρ inp.f = R.srcVal inp.src.f ∧
    (∃ s, inp.src.steps[0]? = some s ∧ s.kind = inp.kind.srcKind ∧
      R.ρ (zTop inp.m) = R.srcVal s.arg ∧
      (argsTop inp.T)[0]? = some (inp.kind.storedKind, from0 inp.m c.X)) ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i + 1]? = some s →
      (argsTop inp.T)[i + 1]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg :=
  @Risch.G0.Sub.checkSrcS_sound

/-- J8 `checkParamS_unique`. -/
example : ∀ {inp : SubInput} {c₁ c₂ : ParamCert}
    (_h₁ : checkParamS inp c₁ = true) (_h₂ : checkParamS inp c₂ = true), c₁ = c₂ :=
  @Risch.G0.Sub.checkParamS_unique

end Risch.G0.Sub.TestSource
