import Risch.P11b.Spec.OracleAll
import Risch.P11b.Body
import Risch.Run.Headline
import Risch.Run.CitedUndecided

/-!
# P11b: the headlines for `risch'` (statements v4, decision 4: no `hT`)

As P11a's headlines (`Risch/Run/Headline.lean`, `UnknownIff.lean`, `CitedUndecided.lean`), with
the run on every regular tower (`runUW`) in place of P11a's (`runUWith`):
* `risch'_sound`: every answer holds in every realization;
* `risch'_ne_internal`: never `notYetImplemented` or `internalError` (the totality headline);
* `risch'_unknown_sound`, `risch'_unknown_iff`, `risch'_cited_undecided`, `trueOracle_agree'`.
-/

universe u

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Rde
open scoped Differential

/-- `risch'` answers `unknown (parametricLogDeriv qs)` only from the run's `undecided qs`. -/
theorem runUW_of_risch'_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    runUW expFam T f = .undecided qs := by
  unfold risch' at h
  cases hr : runUW expFam T f with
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

/-- **Soundness** on regular towers (statements v4 `risch'_sound`). -/
theorem risch'_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := by
  unfold risch'
  cases hr : runUW expFam T f with
  | int v logs roots =>
    simp only
    split_ifs with hc
    · exact integral_holds _ hc ρ
    · trivial
  | no => exact transfer_negative hreg ρ f (runUW_no C expFam expFam_correct_all T hreg f hr)
  | undecided qs => simp only; split_ifs <;> trivial
  | internalError => trivial
  | notYetImplemented => trivial

/-- **The `unknown` corollary** (statements v4 `risch'_unknown_sound`): if every cited question
is unsolvable, `∫ f` is not elementary (new constants allowed). -/
theorem risch'_unknown_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  transfer_negative hreg ρ f
    ((runUW_undecided C expFam expFam_correct_all T hreg f qs
      (runUW_of_risch'_unknown T f qs hne h)).2 hno)

/-- **Verdict invariance** (the rule-9c audit, 2026-11-15): on a regular tower, `∫ f` is elementary
iff the run answers `int`, for **every** correct, decisive PLD oracle. So the verdict does not depend
on which checked `z` an oracle's `yes m z` returns (`z` is determined only up to a constant factor).
This is the ∀-choice form (rule 9c (a′)) behind `risch_unknown_iff`. -/
theorem runUW_int_iff_of_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc)
    (hd : OracleDecisive orc) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW orc T f = .int v logs roots := by
  constructor
  · intro hel
    obtain ⟨h1, h2⟩ := runUW_total orc hc T hreg f
    cases hr : runUW orc T f with
    | int v logs roots => exact ⟨v, logs, roots, rfl⟩
    | no =>
      exact absurd hel (transfer_negative hreg ρ f (runUW_no C orc hc T hreg f hr))
    | undecided qs' => exact absurd hr (runUW_decided orc hd T f qs')
    | internalError => exact absurd hr h1
    | notYetImplemented => exact absurd hr h2
  · rintro ⟨v, logs, roots, hr⟩
    exact (integral_holds _ (runUW_int_check orc T f v logs roots hr) ρ).anyConstants

/-- Any two correct, decisive PLD oracles agree on whether the run answers `int`. -/
theorem runUW_int_iff_oracles (o₁ o₂ : ElemOracleFam) (h₁ : OracleCorrectAll o₁)
    (d₁ : OracleDecisive o₁) (h₂ : OracleCorrectAll o₂) (d₂ : OracleDecisive o₂) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (ρ : Realization T C L) :
    (∃ v logs roots, runUW o₁ T f = .int v logs roots) ↔
      ∃ v logs roots, runUW o₂ T f = .int v logs roots :=
  (runUW_int_iff_of_correct o₁ h₁ d₁ T hreg f ρ).symm.trans
    (runUW_int_iff_of_correct o₂ h₂ d₂ T hreg f ρ)

/-- On a regular tower, `∫ f` is elementary iff the true-oracle run answers `int` (the instance
`orc := trueOracle` of `runUW_int_iff_of_correct`; statement unchanged). -/
theorem runUW_trueOracle_int_iff {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  runUW_int_iff_of_correct trueOracle trueOracle_correct_all trueOracle_decisive T hreg f ρ

/-- **P11-iff on every regular tower** (statements v4 `risch'_unknown_iff`). -/
theorem risch'_unknown_iff {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (_h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  runUW_trueOracle_int_iff T hreg f ρ

end Model

/-- **The totality headline** (statements v4 `risch'_ne_internal`, decision 4). -/
theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := by
  obtain ⟨h1, h2⟩ := runUW_total expFam expFam_correct_all T hreg f
  unfold risch'
  cases hr : runUW expFam T f with
  | int v logs roots =>
    simp only [runUW_int_check expFam T f v logs roots hr, ↓reduceDIte]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | no => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | undecided qs =>
    have hne := (runUW_undecided (AlgebraicClosure ℚ) expFam expFam_correct_all T hreg f qs hr).1
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceDIte]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | internalError => exact absurd hr h1
  | notYetImplemented => exact absurd hr h2

/-- **Every cited question is one the run's oracle left undecided** (statements v4
`risch'_cited_undecided`). -/
theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=
  runUW_cited expFam T f qs (runUW_of_risch'_unknown T f qs hne h)

/-- **Where `risch'`'s run decides, the true-oracle run gives the same kind of answer**
(statements v4 `trueOracle_agree'`). -/
theorem trueOracle_agree' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runUW expFam T f = .int v logs roots) →
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots) ∧
    (runUW expFam T f = .no → runUW trueOracle T f = .no) := by
  obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization T hreg (AlgebraicClosure ℚ)
  have hiff := runUW_trueOracle_int_iff T hreg f ρ
  refine ⟨fun ⟨v, logs, roots, hr⟩ => hiff.mp
    (integral_holds _ (runUW_int_check expFam T f v logs roots hr) ρ).anyConstants, fun hr => ?_⟩
  have hne : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
    transfer_negative hreg ρ f (runUW_no _ expFam expFam_correct_all T hreg f hr)
  obtain ⟨h1, h2⟩ := runUW_total trueOracle trueOracle_correct_all T hreg f
  cases ht : runUW trueOracle T f with
  | no => rfl
  | int v logs roots => exact absurd (hiff.mpr ⟨v, logs, roots, ht⟩) hne
  | undecided qs => exact absurd ht (runUW_decided trueOracle trueOracle_decisive T f qs)
  | internalError => exact absurd ht h1
  | notYetImplemented => exact absurd ht h2

end Risch.P11b
