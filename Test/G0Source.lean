import Risch

/-!
# ADR 0009, stage S2b: G11 and G12 against their signed-off texts

Each `example` is the statement as signed off (ADR 0009, Appendix A as at `7038316`), with the
draft's section variables made explicit, closed by the proved theorem.
-/

namespace Risch.G0.TestSource

open Risch Risch.G0
open scoped Differential

universe u

/-- G11 `toT_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} {c : ParamCert} (_hc : checkParam inp c = true)
    (R : OrigRealization inp C L) {e : XYExpr} {v : Lvl inp.m} (_he : toT c inp.m e = some v),
    R.ρ v = R.srcVal e :=
  @toT_sound

/-- G12 `checkSrc_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} {c : ParamCert} (_hc : checkParam inp c = true)
    (_hs : checkSrc inp c = true) (R : OrigRealization inp C L),
    R.ρ inp.f = R.srcVal inp.src.f ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i]? = some s →
      (argsTop inp.T)[i]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg :=
  @checkSrc_sound

end Risch.G0.TestSource
