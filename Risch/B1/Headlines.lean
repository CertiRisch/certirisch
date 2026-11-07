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

/-- **Soundness of `rischB`** on regular towers. -/
theorem rischB_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (rischB T f).Holds ρ := by
  unfold rischB
  cases hr : runUW combFam T f with
  | int v logs roots =>
    simp only
    split_ifs with hc
    · exact integral_holds _ hc ρ
    · trivial
  | no => exact transfer_negative hreg ρ f (runUW_no C combFam combFam_correct T hreg f hr)
  | undecided qs => simp only; split_ifs <;> trivial
  | internalError => trivial
  | notYetImplemented => trivial

/-- **`rischB`'s `unknown` corollary** on regular towers. -/
theorem rischB_unknown_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischB T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  transfer_negative hreg ρ f
    ((runUW_undecided C combFam combFam_correct T hreg f qs
      (runUW_of_rischB_unknown T f qs hne h)).2 hno)

end Model

/-- **`rischB`'s totality** on regular towers. -/
theorem rischB_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    rischB T f ≠ .unknown .notYetImplemented ∧ rischB T f ≠ .unknown .internalError := by
  obtain ⟨h1, h2⟩ := runUW_total combFam combFam_correct T hreg f
  unfold rischB
  cases hr : runUW combFam T f with
  | int v logs roots =>
    simp only [runUW_int_check combFam T f v logs roots hr, ↓reduceDIte]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | no => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | undecided qs =>
    have hne := (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct T hreg f qs hr).1
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceDIte]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | internalError => exact absurd hr h1
  | notYetImplemented => exact absurd hr h2

end Risch.B1
