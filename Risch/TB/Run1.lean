import Risch.TB.Interface

/-!
# ADR 0055, stage 1: the run's conservativity (TB-S4) and the builder's re-check (TB-S5)
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-S4. Conservativity (rule 14, checklist item 11).** Where ADR 0044's run answers, the run
answers the same. -/
theorem integrateC_viaP (R : RunC K₀ K) (e₀ : ExprK K₀) (c : RepCertK) (o : RepOutK K₀)
    (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true) (r : RischResultK o.T o.top)
    (hP : integrateP buildS e₀ = .ran c o h hL r) :
    integrateC R e₀ = .viaP (.ran c o h hL r) := by
  unfold integrateC
  rw [hP]

/-- The builder's local re-check: a certificate it returns passes the checker. -/
theorem checked_ok {cf : BCfg K₀ K} {e₀ : ExprK K₀} {c c' : RepCertC K₀ K}
    (h : (match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
      | .ok _ => (.ok c : Except RefuseC (RepCertC K₀ K))
      | .error m => .error (.internal s!"checker: {m}")) = .ok c') :
    c' = c ∧ ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  cases hr : repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
  | error m => rw [hr] at h; cases h
  | ok o => rw [hr] at h; cases h; exact ⟨rfl, o, rfl⟩

/-- **TB-S5. The builder's certificates pass the checker.** -/
theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  unfold buildC buildCT at h
  simp only at h
  split at h
  · split_ifs at h <;> cases h
  · cases h
  · cases h
  · cases h
  · split_ifs at h with hev
    · obtain ⟨rfl, hc⟩ := checked_ok h; exact hc
    · split at h
      · split_ifs at h with hd
        · obtain ⟨rfl, hc⟩ := checked_ok h; exact hc
        · obtain ⟨rfl, hc⟩ := checked_ok h; exact hc
      · obtain ⟨rfl, hc⟩ := checked_ok h; exact hc

end Statements

end Risch.TB
