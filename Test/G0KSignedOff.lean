import Risch.G0K.Exists

/-!
# ADR 0012: R1, K0, K1, K1′, K2, K3 against their signed-off texts

Each `example` is the statement as signed off (ADR 0012, Appendix A as at `5a759ea`), with the
draft's section variables made explicit (`{K : Type} [Field K] [DecidableEq K] [CharZero K]`, then
`{C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]`)
and the draft's namespace `Risch.Draft12` read as the library's (`Risch` for Part R and Q,
`Risch.G0K` for Part G), closed by the proved theorem. Binders and types copied verbatim. The
definitions E5–E9 are Appendix A's text (`Risch/G0K/Defs.lean`, copied by script); their bodies are
pinned below by equations closed by `rfl`.
-/

namespace Risch.G0K.TestSignedOff

open Risch Risch.G0 Risch.G0K
open scoped Differential

universe u

set_option linter.unusedVariables false

/-- R1. `levelDataK_rat`. -/
example : ∀ n, levelDataK ℚ n = Risch.levelData n := @Risch.levelDataK_rat

/-- K0. `deriv_eq_zero_of_isAlgebraic`. -/
example : ∀ {L : Type u} [Field L] [CharZero L] [Differential L]
    {a : L} (ha : IsAlgebraic ℚ a), a′ = 0 :=
  @Risch.deriv_eq_zero_of_isAlgebraic

/-- K1. `rischG0K_sound`. -/
example : ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] [Algebra.IsAlgebraic ℚ K] (prod : G0KInput K → Option (G0KWitness K))
    (inp : G0KInput K) (R : OrigRealizationK inp C L), (rischG0K prod inp).Holds R :=
  @Risch.G0K.rischG0K_sound

/-- K1′. `rischG0K_hasElementaryIntegral`. -/
example : ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] [Algebra.IsAlgebraic ℚ K] [CharZero L]
    (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) (R : OrigRealizationK inp C L)
    {w : G0KWitness K} {hc : checkParamK inp w = true} {hs : checkSrcK inp w = true}
    {ic : IntegralCert K} {hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true}
    (h : rischG0K prod inp = .integral w hc hs ic hi),
    HasElementaryIntegral L (R.srcVal inp.src.f) :=
  @Risch.G0K.rischG0K_hasElementaryIntegral

/-- K2. `exists_origRealizationK`. -/
example : ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (σ : K →+* C),
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (R : OrigRealizationK inp C L), ∀ c : K, R.ρ (LvlK.const c) = algebraMap C L (σ c) :=
  @Risch.G0K.exists_origRealizationK

/-- K3. `rischG0K_refused_iff`. -/
example : ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K),
    (rischG0K prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0K prod inp = .refused .certificateRejected ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = false) ∧
    (rischG0K prod inp = .refused .sourceMismatch ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = false) ∧
    (rischG0K prod inp = .refused .noIntegral ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = none) ∧
    (rischG0K prod inp = .refused .integralRejected ↔
      ∃ w ic, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = some ic ∧ checkIntegral (show Frac K from gOfK inp w).1 ic = false) :=
  @Risch.G0K.rischG0K_refused_iff

/-! ### The definitions' bodies (E7, E9), pinned by `rfl` -/

section Bodies
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

example (inp : G0KInput K) (w : G0KWitness K) : checkParamK inp w =
    (decide (1 ≤ inp.n) && decide (w.Y ^ inp.n = substK w.X (ofQ inp.a)) &&
      decide (evalCoordK inp.coord w.X w.Y = LvlK.x 0) && decide (degXK w.X = inp.n)) := rfl

example (inp : G0KInput K) (w : G0KWitness K) :
    checkSrcK inp w = (inp.src.steps.isEmpty && decide (toTK w inp.src.f = some inp.f)) := rfl

example (inp : G0KInput K) (w : G0KWitness K) :
    gOfK inp w = inp.f * (TowerK.base : TowerK K 0).D w.X := rfl

example {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] {inp : G0KInput K}
    (R : OrigRealizationK inp C L) (w : G0KWitness K) (hc : checkParamK inp w = true)
    (hs : checkSrcK inp w = true) (ic : IntegralCert K)
    (hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true) :
    (G0KResult.integral w hc hs ic hi).Holds R =
      (inp.src.steps = [] ∧ inp.src.f.hasGen = false ∧
        R.srcVal inp.src.f = (R.ρ (ofRatFnK ic.v))′ +
          (ic.logs.map fun cG =>
            R.ρ (LvlK.const cG.1) * Differential.logDeriv (R.ρ (ofPolyK cG.2))).sum) := rfl

end Bodies

end Risch.G0K.TestSignedOff
