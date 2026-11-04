import Risch.Run.IntCheck
import Risch.Run.RischSound

/-!
# The log-tower headlines (ADR 0005 P0, as signed off; P10c)

* `risch_ne_unknown_of_logTower`: on a regular log tower `risch` never answers `unknown`. The run
  answers neither `internalError` nor `notYetImplemented` (`runX_total`), and its own `int`
  certificate passes S14′ (`runX_int_check`), so the checked branch is taken.
* `risch_correct_logTower`: realizations exist (`exists_realization`), every answer holds in every
  realization (`risch_sound`), and `unknown` never occurs (`risch_ne_unknown_of_logTower`).
-/

universe u

namespace Risch

open Risch.Run

/-- **Completeness on log towers** (P0, as signed off; review M-1, class A). -/
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := by
  obtain ⟨h1, h2⟩ := runX_total T hT hreg f
  unfold risch
  simp only [(Tower.isLogB_iff T).mpr hT, ↓reduceIte]
  cases hr : runX T f with
  | int v logs roots =>
    simp only [runX_int_check T f v logs roots hr, ↓reduceDIte]
    exact fun h => (nomatch h)
  | no => exact fun h => (nomatch h)
  | internalError => exact absurd hr h1
  | notYetImplemented => exact absurd hr h2

/-- **Headline for log towers** (P0, as signed off; review M-1): realizations exist, every answer
holds in every realization, and `risch` never answers `unknown`. -/
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T hreg f ρ,
    fun r => risch_ne_unknown_of_logTower T hT hreg f r⟩

end Risch
