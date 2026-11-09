import Risch

/-!
# Controls for ℚ-log form (ADR 0007, Conjecture K1; K3): S1–S3 need `hreg`

S1–S3's proofs with the regularity hypothesis found by `assumption` compile when `hreg` is in
context and fail without it (K3's `K3Snegctl.lean`: 3 errors). Each negative check has its positive
twin, so the `fail_if_success` cannot pass for an unrelated reason. The semantic control
(`semantic_ctl`, `l1_needs_hf`) is in `Test/Kernel/QLogSemantic.lean`, for its memory.
-/

namespace Risch.Test.QLogControls

open Risch Risch.QLog Risch.Exp Risch.Run Risch.Rde Risch.P11b
open scoped Differential

/-! ### Syntactic: S1–S3 need `hreg` -/

section Hreg
variable (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
  (h : runUW orc T f = .undecided qs)

-- positive twins: with `hreg` in context, `assumption` finds it
example (hreg : IsRegularTower T) : ∀ q ∈ qs, q.site = .specialDenom → q.QLog :=
  fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inl hs)
example (hreg : IsRegularTower T) : ∀ q ∈ qs, q.site = .degreeBound → q.QLog :=
  fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inr (Or.inl hs))
example (hreg : IsRegularTower T) : ∀ q ∈ qs, q.site = .cancel → q.QLog :=
  fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inr (Or.inr hs))

-- negative: the same proofs without `hreg` fail
include h in
example : True := by
  fail_if_success
    have : ∀ q ∈ qs, q.site = .specialDenom → q.QLog :=
      fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inl hs)
  trivial
include h in
example : True := by
  fail_if_success
    have : ∀ q ∈ qs, q.site = .degreeBound → q.QLog :=
      fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inr (Or.inl hs))
  trivial
include h in
example : True := by
  fail_if_success
    have : ∀ q ∈ qs, q.site = .cancel → q.QLog :=
      fun q hq hs => runUW_ga orc T (by assumption) f qs h q hq (Or.inr (Or.inr hs))
  trivial

end Hreg

end Risch.Test.QLogControls
