import Risch.TanP.Model

/-!
# ADR 0053 T5 (end): the refusal reasons (TP-S8b) and the stage's `CompleteOn` (TP-S10)

**TP-S8b.** `undefined` exactly when `e` is in the class and defined in no germ model: (⇒) a germ
model in which `e` is defined is one of TP-S6's, which would compute the problem; (⇐) not
`outOfClass` (TP-S8a), and not computed, since a computed problem is valid (TP-S7 at `hK`'s `κ`).

**TP-S10.** `sound` is TP-S3; `total` TP-S6 then TP-S4's form of the run; `refused_of_invalid`
TP-S7 (a computed problem is valid); `refused_meaning` TP-S8a and TP-S8b (TD7: `undefined` claims
`¬ TanValid e` alone, re-review L-1).
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Risch.Analytic
open scoped Differential

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- A valid input gets a computed problem when it is in the class (TP-S6 on its germ model). -/
theorem toTan_ok_of_valid (e : ExprT K) (he : InTanClass e) (hv : TanValid e) :
    ∃ p, toTan e = .ok p := by
  obtain ⟨κ, z₀, T, hd⟩ := hv
  exact toTan_complete e he ((algebraMap ℂ (M z₀)).comp κ) (fun c => const_deriv z₀ _) T
    (Risch.Analytic.X z₀) (X_deriv z₀) hd

/-- A computed problem is valid (TP-S7). -/
theorem valid_of_toTan (hK : Nonempty (K →+* ℂ)) (e : ExprT K) (p : TanProblem K)
    (hp : toTan e = .ok p) : TanValid e := by
  obtain ⟨κ⟩ := hK
  obtain ⟨T, -, -, -, hd⟩ := tanRun_nonvacuous e p hp κ 0
  exact ⟨κ, 0, T, hd⟩

/-- **TP-S8b. `undefined`, exactly.** -/
theorem toTan_undefined_iff (e : ExprT K) (hK : Nonempty (K →+* ℂ)) :
    toTan e = .error .undefined ↔ InTanClass e ∧ ¬ TanValid e := by
  constructor
  · intro h
    have he : InTanClass e := by
      by_contra hn
      rw [(toTan_outOfClass_iff e).mpr hn] at h
      cases h
    refine ⟨he, fun hv => ?_⟩
    obtain ⟨p, hp⟩ := toTan_ok_of_valid e he hv
    rw [hp] at h; cases h
  · rintro ⟨he, hv⟩
    cases h : toTan e with
    | ok p => exact absurd (valid_of_toTan hK e p h) hv
    | error w =>
      cases w with
      | outOfClass => exact absurd he ((toTan_outOfClass_iff e).mp h)
      | undefined => rfl

theorem toTan_of_tanRun_refused (e : ExprT K) (why : TanRefuse) (h : tanRun e = .refused why) :
    toTan e = .error why := by
  cases ht : toTan e with
  | ok p => rw [tanRun_eq_ran e p ht] at h; cases h
  | error w => rw [tanRun_eq_refused e w ht] at h; cases h; rfl

/-- **TP-S10. The stage is `CompleteOn` its class.** -/
theorem tanRun_completeOn (hK : Nonempty (K →+* ℂ)) :
    TanCompleteOn (K := K) InTanClass tanRun where
  sound e C L _ _ _ _ _ _ κ hconst hC T X hX hdef := tanRun_sound e κ hconst hC T X hX hdef
  total e hv hs why h := by
    obtain ⟨p, hp⟩ := toTan_ok_of_valid e hs hv
    rw [tanRun_eq_ran e p hp] at h
    cases h
  refused_of_invalid e hv := by
    cases ht : toTan e with
    | ok p => exact absurd (valid_of_toTan hK e p ht) hv
    | error w => exact ⟨w, tanRun_eq_refused e w ht⟩
  refused_meaning e why h := by
    have ht := toTan_of_tanRun_refused e why h
    cases why with
    | outOfClass => exact (toTan_outOfClass_iff e).mp ht
    | undefined => exact ((toTan_undefined_iff e hK).mp ht).2

end Complete

end Risch.TanP
