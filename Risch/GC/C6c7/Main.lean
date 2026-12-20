import Risch.GC.C6c7.Core
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.P8.CompleteM4
import Risch.C7a.Defs

/-!
# ADR 0065 C6c-7 (part 3): the headline `completeOn_MC` and C7a's switch (signed text, draft v1)

Statements and docstrings verbatim from the signed draft v1 (`~/scratch/adr65/c6c/d7/Draft.lean`): T
`completeOn_MC` (from `completeOn_M3`, `completeOn_M4` and S5's parts), S6 `integrateMC_eq_runC7a`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GC.C6c7

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

/-! ## The headline -/

/-- **C6c-7-T `completeOn_MC`** (ADR 0065 §5; pinned alone, unconditional, §28.12). `integrateMC` is sound in every
realization, never refuses a valid input in `SC`, refuses every invalid input, and every refusal's reason is true of
the input for `SC`. -/
theorem completeOn_MC : CompleteOn2 SC integrateMC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro inp Ck L _ _ _ _ _ _ _ R
    have h3 := Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
    have h4 := Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R
    have h0 := integrateMCc_sound inp Ck L R
    unfold integrateMC
    rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w
    · rw [e3] at h3; exact h3
    · rw [e3] at h3; exact h3
    · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w'
      · rw [e4] at h4; exact h4
      · rw [e4] at h4; exact h4
      · exact h0
  · intro inp hv hS why h
    unfold integrateMC at h
    rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w <;> simp only [e3] at h
    · cases h
    · cases h
    · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w' <;> simp only [e4] at h
      · cases h
      · cases h
      · exact integrateMCc_total inp hv hS why h
  · intro inp hv
    obtain ⟨w, e3⟩ := Risch.AlgC.M3.completeOn_M3.refused_of_invalid inp hv
    obtain ⟨w', e4⟩ := Risch.AlgC.M4.P8.completeOn_M4.refused_of_invalid inp hv
    obtain ⟨why, hc⟩ := integrateMCc_refused_of_invalid inp hv
    refine ⟨why, ?_⟩
    unfold integrateMC
    simp only [e3, e4, hc]
  · intro inp why h
    unfold integrateMC at h
    rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w <;> simp only [e3] at h
    · cases h
    · cases h
    · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w' <;> simp only [e4] at h
      · cases h
      · cases h
      · exact integrateMCc_refused inp why h

/-! ## Unpinned helpers and corollaries -/

/-- **C6c-7-S6 (checklist item 11, for C7a's switch).** Wherever `runC7a` answers, `integrateMC` gives the same
answer: both try milestone 3 and milestone 4 first, and `integrateMC0` answers only at genus `0`, where `integrateMCc`
is `integrateMC0`. -/
theorem integrateMC_eq_runC7a (inp : AlgInput) (h : ∀ why, Risch.C7a.runC7a inp ≠ .refused why) :
    integrateMC inp = Risch.C7a.runC7a inp := by
  unfold integrateMC
  unfold Risch.C7a.runC7a at h ⊢
  rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w <;> simp only [e3] at h ⊢
  rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w' <;> simp only [e4] at h ⊢
  unfold integrateMCc
  have hg : genusMC inp = 0 := by
    by_contra hg
    have hv : ¬ inp.C.Valid = false := fun hv => h .invalidCurve (by unfold integrateMC0; rw [if_pos hv])
    have hd : ¬ inp.den = 0 := fun hd => h .zeroDenominator (by unfold integrateMC0; rw [if_neg hv, if_pos hd])
    apply h .outOfScope
    unfold integrateMC0
    rw [if_neg hv, if_neg hd]
    unfold genusMC at hg
    split
    · rename_i B mc Bi mci δ hacc
      simp only [hacc] at hg
      rw [if_neg]
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun _ => hg
    · rfl
  rw [if_pos hg]

end Risch.GC.C6c7
