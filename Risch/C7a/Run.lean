import Risch.C7a.Defs
import Risch.Analytic.BranchGerm

/-!
# ADR 0065 C7a: the run's soundness, refusals and germ reading (C7a-S2, S3, S4)

Signed off as draft v2.1 (ADR 0065 §29.7). Cites only pinned statements: `completeOn_M3` (ADR 0060), `completeOn_M4`
(release statements), `integrateMC0_sound`, `integrateMC0_refused` (ADR 0065), `germ_holds` (ADR 0067).
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a

open Risch Risch.AlgC Risch.AlgC.M2

/-- **C7a-S2 (every realization).** The run's answer holds in every realization (from `completeOn_M3.sound`,
`completeOn_M4.sound`, `integrateMC0_sound`). -/
theorem runC7a_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (runC7a inp).Holds R := by
  have h3 := Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
  have h4 := Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R
  have h0 := Risch.GC.C6c.integrateMC0_sound inp Ck L R
  unfold runC7a
  rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w
  · rw [e3] at h3; exact h3
  · rw [e3] at h3; exact h3
  · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w'
    · rw [e4] at h4; exact h4
    · rw [e4] at h4; exact h4
    · exact h0

/-- **C7a-S3 (the germ reading, for the status line).** At every branch of `y` at every point: from C7a-S2 and
ADR 0067's `germ_holds`. -/
theorem runC7a_germ {z₀ : ℂ} {inp : AlgInput} {Y : Risch.Analytic.M z₀}
    (hY : Risch.Analytic.A8.CurveBranch z₀ inp Y) : Risch.Analytic.A8.GermHolds hY (runC7a inp) :=
  Risch.Analytic.A8.germ_holds hY (runC7a inp) fun Ck L _ _ _ _ _ _ _ R => runC7a_sound inp Ck L R

/-- **C7a-S4 (refusals).** The run refuses only when all three runs refuse, and then for the genus-0 run's reason: off
`SC ∧ genus = 0` (`integrateMC0_refused`). -/
theorem runC7a_refused (inp : AlgInput) (why : AlgRefuse) (h : runC7a inp = .refused why) :
    why.Meaning (fun inp => Risch.GC.C6c.SC inp ∧ Risch.GC.C6c.genusMC inp = 0) inp := by
  unfold runC7a at h
  rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w <;> simp only [e3] at h
  · cases h
  · cases h
  · rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w' <;> simp only [e4] at h
    · cases h
    · cases h
    · exact Risch.GC.C6c.integrateMC0_refused inp why h

end Risch.C7a
