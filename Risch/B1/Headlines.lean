import Risch.B1.Run
import Risch.P11b.Spec.Headlines
import Risch.Run.UnknownLocal

universe u

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b

/-! ### `rischB` on regular towers (as `risch'`'s, `Risch/P11b/Spec/Headlines.lean`, with `combFam`
and S6) -/

/-- `rischB` answers `unknown (parametricLogDeriv qs)` only from the run's `undecided qs`. -/
theorem runUW_of_rischB_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischB T f = .unknown (.parametricLogDeriv qs hne)) :
    runUW combFam T f = .undecided qs := by
  unfold rischB at h
  cases hr : runUW combFam T f with
  | int v logs roots => rw [hr] at h; simp only at h; split_ifs at h; cases h
  | no => rw [hr] at h; cases h
  | undecided qs' =>
    rw [hr] at h
    simp only at h
    split_ifs at h with h'
    · cases h; rfl
    · cases h
  | internalError => rw [hr] at h; cases h
  | notYetImplemented => rw [hr] at h; cases h

section Model

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

end Model

end Risch.B1
