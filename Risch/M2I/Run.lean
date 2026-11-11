import Risch.BuildK.Check

/-!
# ADR 0018, R1–R2: the `integral` run over `K` and its meaning (signed off 2026-11-11, draft v2)

Appendix A's `R.lean`, definitions part, verbatim (`RepOutK.get`, `IntResultK`, `integrateK`,
`IntResultK.Holds`). v2 (review M-1, option (b)): there is no report exit; any failure to build
`e + G` is a refusal. The statements K17–K20 are in `Risch/M2I/Sound.lean`.
-/

universe u

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-! ## R1: the answer and the run -/

/-- **R1.** The value of a position in a checked output (the first entry; positions are unique). -/
def RepOutK.get (o : RepOutK K) (p : ℕ) : Option (LvlK K o.n) :=
  (o.vals.find? (·.1 = p)).map (·.2)

/-- **R1.** The answer for `e` with a producer's antiderivative `G`: `integral` (the checked joint
representation of `e + G`, and the identity `D(value of G) = value of e` decided in `LvlK K n`),
or a refusal (claims nothing). v2 (review M-1, option (b)): there is no report exit. A builder
report on `e + G` can be caused by the witness `G` (rule 9c), so it is a refusal. -/
inductive IntResultK (e G : ExprK K) where
  | integral (c : RepCertK) (o : RepOutK K)
      (hrep : repOfK (ExprK.add e G) c = .ok o)
      (hid : ∃ ve vG, o.get ((ExprK.add e G).subterms.idxOf e) = some ve ∧
        o.get ((ExprK.add e G).subterms.idxOf G) = some vG ∧ o.T.D vG = ve)
  | refused (why : String)

/-- **R1. The run** (rule 9c: the tower, the values and every identity are computed from `e` and
`G`; the builder's witnesses are re-checked): build the joint expression `e + G` (ADR 0008's
builder over `K`), check it, then decide `D(value of G) = value of e`. Any failure to build `e + G`
(a builder report or failure) is a refusal (v2, review M-1). -/
def integrateK (e G : ExprK K) : IntResultK e G :=
  let j := ExprK.add e G
  match buildK j with
  | .rep c =>
    match hr : repOfK j c with
    | .ok o =>
      match hve : o.get (j.subterms.idxOf e), hvG : o.get (j.subterms.idxOf G) with
      | some ve, some vG =>
        if hid : o.T.D vG = ve then
          .integral c o hr ⟨ve, vG, hve, hvG, hid⟩
        else .refused "the identity G′ = e fails"
      | _, _ => .refused "a value is missing"
    | .error m => .refused m
  | .report _ => .refused "the certificate does not build: a report on e + G"
  | .failed m => .refused m

/-! ## R2: what an answer means -/

variable {L : Type u} [Field L] [Differential L]

/-- **R2.** In `S` at `X`, constants through `σ`: `integral` means `e = G′` (the certificate's
identity); refusals claim nothing. -/
def IntResultK.Holds {e G : ExprK K} (σ : K →+* L) (S : ExpLog L) (X : L) :
    IntResultK e G → Prop
  | .integral .. => e.eval σ S X = (G.eval σ S X)′
  | .refused _ => True

end Risch.M2I
