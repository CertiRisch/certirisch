import Risch.Hyp.LogCert
import Risch.Hyp.EvenPart

/-!
# ADR 0011 amendment A (signed off 2026-11-20): HypB

**S-E3 (HypB)** `HypBResult.holds_iff_holdsOdd`; **S-E7b, S-E7c (HypB)**. The definitions
(`HypBFull`, `HypBResult.fullCert`, `HypBFull.val`, F5's amended `integralLog` clause) are in
`Risch/Hyp/LogCert.lean`.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E3 (HypB).** In every realization, the amended meaning is the one signed off before the
amendment. -/
theorem HypBResult.holds_iff_holdsOdd {inp : HypInput} (R : HypRealization inp C L)
    (r : HypBResult inp) : r.Holds R ↔ r.HoldsOdd R := by
  cases r with
  | stage2a r => exact HypResult.holds_iff_holdsOdd R r
  | integralLog c h =>
    simp only [HypBResult.HoldsOdd, HypBResult.Holds, HypBFull.val, HypLogCert.logVal,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementaryLog c c₂ h hl => exact Iff.rfl
  | refused why whyLog => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-E7b (HypB).** -/
theorem HypBResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypBResult inp)
    (h : r.Holds R) {f : HypBFull inp} (hf : r.fullCert = some f) :
    R.srcVal = HypBFull.val R f := by
  cases r with
  | stage2a r =>
    cases r with
    | integral c hc hb =>
      simp only [HypBResult.fullCert, Option.some.injEq] at hf
      subst hf
      rw [show HypBFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩ =
          HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩ by
        simp [HypBFull.val, HypFull.val]]
      exact h.2
    | notElementary c hc hl => simp [HypBResult.fullCert] at hf
    | refused why => simp [HypBResult.fullCert] at hf
  | integralLog c hc =>
    simp only [HypBResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementaryLog c c₂ hc hl => simp [HypBResult.fullCert] at hf
  | refused why whyLog => simp [HypBResult.fullCert] at hf

/-- **S-E7c (HypB).** -/
theorem HypBResult.fullCert_isSome_iff {inp : HypInput} (r : HypBResult inp) :
    r.fullCert.isSome ↔
      (∃ c hc hb, r = .stage2a (.integral c hc hb)) ∨ ∃ c hc, r = .integralLog c hc := by
  rcases r with ((c | c | why) | c | c | why)
  · exact ⟨fun _ => .inl ⟨c, ‹_›, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]
  · exact ⟨fun _ => .inr ⟨c, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]

end Risch.Hyp.EvenPart
