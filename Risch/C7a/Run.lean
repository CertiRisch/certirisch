import Risch.C7a.Defs
import Risch.GC.C6c7.Main
import Risch.Analytic.BranchGerm

/-!
# ADR 0065 C7a: the run's soundness, refusals and germ reading (C7a-S2, S3, S4)

Signed off as draft v2.1 (ADR 0065 §29.7). Cites only pinned statements: since C7a's switch to `integrateMCc` (itself removed in ADR 0065 §28.59)
(ADR 0065 §29.15), C6c-7's headline `completeOn_MC` (ADR 0065), through `runC7a_eq_integrateMC`; and `germ_holds`
(ADR 0067). Before the switch S2 and S4 cited `completeOn_M3`, `completeOn_M4`, `integrateMC0_sound` and
`integrateMC0_refused`; the statements are unchanged.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a

open Risch Risch.AlgC Risch.AlgC.M2

/-- Since C7a's switch (ADR 0065 §29.15), the run is C6c-7's `integrateMC` (the same body). -/
theorem runC7a_eq_integrateMC (inp : AlgInput) : runC7a inp = Risch.GC.C6c7.integrateMC inp := by
  unfold runC7a Risch.GC.C6c7.integrateMC
  rfl

/-- **C7a-S2 (every realization).** The run's answer holds in every realization (from `completeOn_MC.sound`). -/
theorem runC7a_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (runC7a inp).Holds R := by
  rw [runC7a_eq_integrateMC]
  exact Risch.GC.C6c7.completeOn_MC.sound inp Ck L R

/-- **C7a-S3 (the germ reading, for the status line).** At every branch of `y` at every point: from C7a-S2 and
ADR 0067's `germ_holds`. -/
theorem runC7a_germ {z₀ : ℂ} {inp : AlgInput} {Y : Risch.Analytic.M z₀}
    (hY : Risch.Analytic.A8.CurveBranch z₀ inp Y) : Risch.Analytic.A8.GermHolds hY (runC7a inp) :=
  Risch.Analytic.A8.germ_holds hY (runC7a inp) fun Ck L _ _ _ _ _ _ _ R => runC7a_sound inp Ck L R

/-- **C7a-S4 (refusals).** The run refuses only when all three runs refuse, and then for a reason true of the input
for `SC ∧ genus = 0` (the statement signed at §29.7; since the switch it follows from `runC7a_refused_SC`). -/
theorem runC7a_refused (inp : AlgInput) (why : AlgRefuse) (h : runC7a inp = .refused why) :
    why.Meaning (fun inp => Risch.GC.C6c.SC inp ∧ Risch.GC.C6c.genusMC inp = 0) inp := by
  have hm : why.Meaning Risch.GC.C6c.SC inp := by
    rw [runC7a_eq_integrateMC] at h
    exact Risch.GC.C6c7.completeOn_MC.refused_meaning inp why h
  cases why with
  | outOfScope => exact fun hS => hm hS.1
  | _ => exact hm

/-- **C7a-S4′ (refusals, since the switch; unpinned).** A refusal's reason is true of the input for `SC`
(`completeOn_MC.refused_meaning`): an `outOfScope` refusal says the input is outside class C, at every genus. -/
theorem runC7a_refused_SC (inp : AlgInput) (why : AlgRefuse) (h : runC7a inp = .refused why) :
    why.Meaning Risch.GC.C6c.SC inp := by
  rw [runC7a_eq_integrateMC] at h
  exact Risch.GC.C6c7.completeOn_MC.refused_meaning inp why h

end Risch.C7a
