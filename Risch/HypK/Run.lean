import Risch.HypK.Sound
import Risch.HypK.EvenPart

/-!
# ADR 0015: M4–M6, the run `rischHypK`

M4 (`rischHypK_sound`), M5 (`rischHypK_base`) and M6 (`rischHypK_refused_iff`), statements
verbatim from ADR 0015's Appendix A (signed off 2026-11-10, draft v2). M5's proof is the
independent review's (`~/scratch/review-adr15/probe/Inst.lean`, `rischHypK_base'`).
-/

universe u

namespace Risch.HypK

open Risch Risch.G0 Risch.G0K Risch.Hyp
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- M4 under L5's body as signed off before ADR 0011 amendment A (`HoldsOdd`): the proof of M4,
which S-E3 (`holds_iff_holdsOdd`) turns into M4 itself. *Proof: `base` is ADR 0013's G3 on
`R.toHypRealization`; `integralLogK` is `checkSrcH_hasGen` and M2; refusals are `True`.* -/
theorem rischHypK_soundOdd [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).HoldsOdd R := by
  unfold rischHypK
  split
  · split
    · trivial
    · split
      · split
        · split
          · next hcur hsrc hl =>
            exact ⟨checkSrcH_hasGen hsrc, checkLogK_srcVal (by simp [hcur, hsrc, hl]) R⟩
          · trivial
        · trivial
      · trivial
  · exact rischHypB_soundOdd prodA prodL inp R.toHypRealization

/-- **M4 (soundness of the run), for every three producers** (its meaning L5 amended by ADR 0011
amendment A, 2026-11-20). *Proof: `rischHypK_soundOdd` and S-E3.* -/
theorem rischHypK_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).Holds R :=
  (Risch.Hyp.EvenPart.HypKResult.holds_iff_holdsOdd R _).2
    (rischHypK_soundOdd prodA prodL prodK inp R)

/-- **M5 (ADR 0013's answers unchanged).** When `rischHypB` answers, `rischHypK` returns it.
*Proof: the review's (`unfold`, `split`).* -/
theorem rischHypK_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (inp : HypInput)
    (h : ∀ why whyLog, rischHypB prodA prodL inp ≠ .refused why whyLog) :
    rischHypK prodA prodL prodK inp = .base (rischHypB prodA prodL inp) := by
  unfold rischHypK
  split
  · next why whyLog hB => exact absurd hB (h why whyLog)
  · rfl

/-- **M6 (refusals, exactly).** The `K` reason is the first check that fails. -/
theorem rischHypK_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (why : HypRefuse) (whyLog : HypLogRefuse) :
    (rischHypK prodA prodL prodK inp = .refused why whyLog .noCertificate ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧ prodK inp = none) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .notCurve ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = false) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .sourceMismatch ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = true ∧ checkSrcH inp = false) ∧
    (rischHypK prodA prodL prodK inp = .refused why whyLog .identityFails ↔
      rischHypB prodA prodL inp = .refused why whyLog ∧
        ∃ c, prodK inp = some c ∧ checkCurve inp c.toCert = true ∧ checkSrcH inp = true ∧
          checkLogK inp c = false) := by
  unfold rischHypK
  rcases hB : rischHypB prodA prodL inp with _ | _ | _ | ⟨why', whyLog'⟩
  · simp
  · simp
  · simp
  · rcases hK : prodK inp with _ | c
    · simp
    · dsimp only
      split_ifs with h1 h2 h3 <;> simp_all

end Risch.HypK
