import Risch

/-!
# ADR 0009, stage S2: G1, G1b, G8 against their signed-off texts

Each `example` is the statement as signed off (ADR 0009, Appendix A as at `7038316`), with the
draft's section variables made explicit, closed by the proved theorem.
-/

namespace Risch.G0.TestParam

open Risch Risch.G0
open scoped Differential

universe u

/-- G1 `checkParam_sound`. -/
example : ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] {inp : G0Input} {c : ParamCert} (_hc : checkParam inp c = true)
    (R : OrigRealization inp C L),
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.w c * (R.ρ (from0 inp.m (Lvl.x 0)))′ = 1 :=
  @checkParam_sound

/-- G1b `checkParam_irreducible`, as amended (lead, 2026-11-09): the signed-off text without
`[IsAlgClosed C]`, which the proof does not use (this only strengthens the statement). -/
example : ∀ {inp : G0Input} {c : ParamCert} (_hc : checkParam inp c = true)
    (C : Type u) [Field C] [CharZero C],
    Irreducible (Polynomial.X ^ inp.n - Polynomial.C (emb C 0 inp.a)) :=
  @checkParam_irreducible

/-- G8 `checkParam_unique`. -/
example : ∀ {inp : G0Input} {c₁ c₂ : ParamCert}
    (_h₁ : checkParam inp c₁ = true) (_h₂ : checkParam inp c₂ = true), c₁ = c₂ :=
  @checkParam_unique

end Risch.G0.TestParam
