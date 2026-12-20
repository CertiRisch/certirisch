import Risch.GC.C6c7.Run
import Risch.GC.C6c.SemSound5
import Risch.GC.C6c.RunARef
import Risch.GC.C6c.SoundIrr
import Risch.GC.C6c5.Sound
import Risch.GC.C6c5.Refused

/-!
# ADR 0065 C6c-7 (part 2): the core run `integrateMCc` is complete on `SC` (signed text, draft v1)

Statements and docstrings verbatim from the signed draft v1 (`~/scratch/adr65/c6c/d7/Draft.lean`): S1
`integrateMCc_sound`, S2 `integrateMCc_refused`, S3 `integrateMCc_total`, S4 `integrateMCc_refused_of_invalid`, S5
`completeOn_MCc`. Each follows the dispatch to `integrateMC0` (C6c-1+2) or `integrateMC1` (C6c-5).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GC.C6c7

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

/-! ## The core run -/

section Core

/-- **C6c-7-S1.** Every answer of the core run holds in every realization (`integrateMC0_sound`,
`integrateMC1_sound`). -/
theorem integrateMCc_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMCc inp).Holds R := by
  unfold integrateMCc
  split
  · exact integrateMC0_sound inp Ck L R
  · exact Risch.GC.C6c.D5.integrateMC1_sound inp Ck L R

/-- **C6c-7-S2.** The core run's refusals mean what they say for the scope `SC` (`integrateMC0_refused` at genus `0`,
`integrateMC1_refused` otherwise: the dispatch supplies the genus conjunct). -/
theorem integrateMCc_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMCc inp = .refused why) :
    why.Meaning SC inp := by
  unfold integrateMCc at h
  split at h
  · rename_i hg
    have hm := integrateMC0_refused inp why h
    cases why <;> simp only [AlgRefuse.Meaning] at hm ⊢
    · exact hm
    · exact hm
    · exact hm
    · exact fun hS => hm ⟨hS, hg⟩
  · rename_i hg
    have hm := Risch.GC.C6c.D5.integrateMC1_refused inp why h
    cases why <;> simp only [AlgRefuse.Meaning] at hm ⊢
    · exact hm
    · exact hm
    · exact hm
    · exact fun hS => hm ⟨hS, hg⟩

/-- **C6c-7-S3.** The core run never refuses a valid input in `SC` (from S2: every reason's meaning contradicts
`Valid ∧ SC`). -/
theorem integrateMCc_total (inp : AlgInput) (hv : inp.Valid) (hS : SC inp) (why : AlgRefuse) :
    integrateMCc inp ≠ .refused why := by
  intro h
  have hm := integrateMCc_refused inp why h
  obtain ⟨hcv, hirr, hd⟩ := hv
  cases why <;> simp only [AlgRefuse.Meaning] at hm
  · rw [hcv] at hm; exact Bool.noConfusion hm
  · exact hm hirr
  · exact hd hm
  · exact hm hS

/-- **C6c-7-S4.** The core run refuses every invalid input (an invalid curve, a zero denominator, or `F` reducible over
`ℚ(x)`: no certificate passes `checkAccept`, `irreducible_of_accept`). -/
theorem integrateMCc_refused_of_invalid (inp : AlgInput) (hv : ¬ inp.Valid) :
    ∃ why, integrateMCc inp = .refused why := by
  have hno : ∀ {B mc Bi mci δ}, AC.checkAccept inp.C B mc Bi mci δ = true → inp.C.Valid = true →
      inp.den ≠ 0 → False := fun hA hcv hd => hv ⟨hcv, irreducible_of_accept hA, hd⟩
  unfold integrateMCc
  split
  · unfold integrateMC0
    by_cases hcv : inp.C.Valid = false
    · exact ⟨_, if_pos hcv⟩
    rw [if_neg hcv]
    by_cases hd : inp.den = 0
    · exact ⟨_, if_pos hd⟩
    rw [if_neg hd]
    have hcv' : inp.C.Valid = true := by simpa using hcv
    split
    · rename_i B mc Bi mci δ _
      have hf : AC.checkAccept inp.C B mc Bi mci δ = false := by
        cases hA : AC.checkAccept inp.C B mc Bi mci δ
        · rfl
        · exact (hno hA hcv' hd).elim
      rw [hf, Bool.false_and]
      exact ⟨_, if_neg (by decide)⟩
    · exact ⟨_, rfl⟩
  · unfold Risch.GC.C6c.D5.integrateMC1
    by_cases hcv : inp.C.Valid = false
    · exact ⟨_, dif_pos hcv⟩
    rw [dif_neg hcv]
    by_cases hd : inp.den = 0
    · exact ⟨_, dif_pos hd⟩
    rw [dif_neg hd]
    have hcv' : inp.C.Valid = true := by simpa using hcv
    split
    · rename_i B mc Bi mci δ _
      have hf : ¬ AC.checkAccept inp.C B mc Bi mci δ = true := fun hA => hno hA hcv' hd
      exact ⟨_, dif_neg hf⟩
    · exact ⟨_, rfl⟩

/-- **C6c-7-S5.** The core run alone is complete on `SC`. -/
theorem completeOn_MCc : CompleteOn2 SC integrateMCc := by
  exact
  { sound := fun inp Ck L _ _ _ _ _ _ _ R => integrateMCc_sound inp Ck L R
    total := fun inp hv hS why => integrateMCc_total inp hv hS why
    refused_of_invalid := fun inp hv => integrateMCc_refused_of_invalid inp hv
    refused_meaning := fun inp why h => integrateMCc_refused inp why h }

end Core

end Risch.GC.C6c7
