import Risch.Exp.Spec.RunU
import Risch.Run.IntCheck
import Risch.Run.RischSound

/-!
# The headlines (ADR 0005 P0, as signed off; P10c; P11a)

`risch` is P11's run (`runU`, its certificate checked; `Risch/Exp/Driver.lean`).
* `rischP11a_sound`: on regular towers every answer holds in every realization (`integral` by the
  checked certificate; `notElementary` by `runU_no` and `transfer_negative`).
* `rischP11a_unknown_sound` (U1 (a), P11): if every cited question is unsolvable, `∫ f` is not
  elementary (new constants allowed).
* `rischP11a_ne_unknown_of_logTower`, `rischP11a_correct_logTower` (P10c's log-tower headlines, reproved:
  on log towers `runU` is P10's `runX`, `runU_eq_runX_of_logTower`).
-/

universe u

namespace Risch

open Risch.Run Risch.Exp

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- On log towers the run is P10's log-tower run. -/
theorem runU_eq_runX_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) :
    runU T f = ofRunResG (runX T f) := by
  have hB : T.isLogBelowExpB = true :=
    (isLogBelowExpB_iff T).mpr (Tower.isLogBelowExp_of_isLogTower T hT)
  unfold runU runUWith
  rw [if_pos hB]
  cases T with
  | base => rfl
  | snoc T' s =>
    cases s with
    | log u hu =>
      have hT' : Tower.isLogB T' = true := (Tower.isLogB_iff T').mpr hT
      show (if Tower.isLogB T' then ofRunResG (runX (T'.snoc (.log u hu)) f) else .notYetImplemented) = _
      rw [if_pos hT']
    | exp b => exact hT.elim

/-- **Soundness** on regular towers (P0, as signed off). -/
theorem rischP11a_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (rischP11a T f).Holds ρ := by
  unfold rischP11a
  cases hr : runU T f with
  | int v logs roots =>
    simp only
    split_ifs with hc
    · exact integral_holds _ hc ρ
    · trivial
  | no =>
    have hB : T.isLogBelowExpB = true := by
      by_contra hB
      unfold runU runUWith at hr
      rw [if_neg hB] at hr
      cases hr
    exact transfer_negative hreg ρ f
      (runU_no T ((isLogBelowExpB_iff T).mp hB) hreg f C hr)
  | undecided qs => simp only; split_ifs <;> trivial
  | internalError => trivial
  | notYetImplemented => trivial

/-- **The `unknown` corollary** (P7.5 §9 item 4; U1 (a); P11 draft, for `risch` after the switch):
if every cited element-form question is unsolvable, `∫ f` is not elementary (new constants
allowed). -/
theorem rischP11a_unknown_sound {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischP11a T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  have hr : runU T f = .undecided qs := by
    unfold rischP11a at h
    cases hr : runU T f with
    | int v logs roots => rw [hr] at h; simp only at h; split_ifs at h <;> cases h
    | no => rw [hr] at h; cases h
    | undecided qs' =>
      rw [hr] at h
      simp only at h
      split_ifs at h with h'
      · cases h; rfl
      · cases h
    | internalError => rw [hr] at h; cases h
    | notYetImplemented => rw [hr] at h; cases h
  exact transfer_negative hreg ρ f ((runU_undecided T hT hreg f C qs hr).2 hno)

/-- **Completeness on log towers** (P0, as signed off; review M-1, class A). -/
theorem rischP11a_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    rischP11a T f ≠ .unknown r := by
  obtain ⟨h1, h2⟩ := runX_total T hT hreg f
  unfold rischP11a
  rw [runU_eq_runX_of_logTower T hT f]
  cases hr : runX T f with
  | int v logs roots =>
    simp only [ofRunResG, runX_int_check T f v logs roots hr, ↓reduceDIte]
    exact fun h => (nomatch h)
  | no => exact fun h => (nomatch h)
  | internalError => exact absurd hr h1
  | notYetImplemented => exact absurd hr h2

/-- **Headline for log towers** (P0, as signed off; review M-1): realizations exist, every answer
holds in every realization, and `risch` never answers `unknown`. -/
theorem rischP11a_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischP11a T f).Holds ρ) ∧
    ∀ r, rischP11a T f ≠ .unknown r :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => rischP11a_sound T hreg f ρ,
    fun r => rischP11a_ne_unknown_of_logTower T hT hreg f r⟩

end Risch
