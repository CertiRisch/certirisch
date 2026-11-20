import Risch.HypK.LogCert
import Risch.Hyp.EvenPartB

/-!
# ADR 0011 amendment A (signed off 2026-11-20): HypK

**S-E3 (HypK)** `HypKResult.holds_iff_holdsOdd`; **S-E7a** `HypBFull.val_toK`; **S-E7b, S-E7c
(HypK)**. The definitions (`HypKFull`, `HypBFull.toK`, `HypKResult.fullCert`, `HypKFull.val`, L5's
amended `integralLogK` clause) are in `Risch/HypK/LogCert.lean`.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E3 (HypK).** -/
theorem HypKResult.holds_iff_holdsOdd {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C L) (r : HypKResult K inp) :
    r.Holds R ↔ r.HoldsOdd R := by
  cases r with
  | base r => exact HypBResult.holds_iff_holdsOdd R.toHypRealization r
  | integralLogK c h =>
    simp only [HypKResult.HoldsOdd, HypKResult.Holds, HypKFull.val, HypLogCertK.logValK,
      certVal_baseInt R.ev R.x_deriv R.const]
  | refused why whyLog whyK => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-E7a.** `toK` keeps the value: HypB's complete certificate read over `K(x)` has, in a
realization over `K`, the value it has over `ℚ(x)`. -/
theorem HypBFull.val_toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypBFull inp) :
    HypKFull.val R (f.toK (K := K)) = HypBFull.val R.toHypRealization f := by
  simp only [HypKFull.val, HypBFull.val, HypBFull.toK, R.agree, List.map_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, R.agree, map_ratCast]

omit [IsAlgClosed C] in
/-- **S-E7b (HypK).** Including `.base` (HypB's certificate, read over `K(x)`). -/
theorem HypKResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) (h : r.Holds R) {f : HypKFull K inp}
    (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [HypBFull.val_toK]
    exact HypBResult.fullCert_val R.toHypRealization r h hg
  | integralLogK c hc =>
    simp only [HypKResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | refused why whyLog whyK => simp [HypKResult.fullCert] at hf

/-- **S-E7c (HypK).** -/
theorem HypKResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : HypKResult K inp) :
    r.fullCert.isSome ↔
      (∃ r', r = .base r' ∧ r'.fullCert.isSome) ∨ ∃ c hc, r = .integralLogK c hc := by
  cases r with
  | base r => simp [HypKResult.fullCert]
  | integralLogK c hc => exact ⟨fun _ => .inr ⟨c, hc, rfl⟩, fun _ => rfl⟩
  | refused why whyLog whyK => simp [HypKResult.fullCert] at *

end Risch.Hyp.EvenPart
