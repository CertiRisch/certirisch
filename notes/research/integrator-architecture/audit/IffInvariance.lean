/-
Rule-9c audit (scratch, 2026-11-15): `risch_unknown_iff`'s right-hand side uses `trueOracle`,
whose `yes m z` picks `z` by classical choice (any `z` with `α = m·η + Dz/z` passes; `c·z`
for a constant `c ≠ 0` does too). Is the iff invariant under that choice?

Proposed fix F1: the existing proof of `runUW_trueOracle_int_iff` uses only `OracleCorrectAll`,
`OracleDecisive` and the integral check, so it holds for EVERY correct, decisive oracle.
This file proves that generalization (proof copied, oracle generalized), and re-derives the
`trueOracle` instance from it. No library change; nothing signed off is touched.
-/
import Risch.P11b.Spec.Headlines

universe u

namespace Risch.P11b
open Risch Risch.Exp Risch.Run Risch.Rde
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **Verdict invariance**: for every correct, decisive PLD oracle (any choice of `z`), the run
answers `int` iff `f` is elementary. So the verdict on the right of `risch_unknown_iff` does not
depend on which checked `z` the oracle returns. -/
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

/-- The existing instance, re-derived. -/
example {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  runUW_int_iff_of_correct trueOracle trueOracle_correct_all trueOracle_decisive T hreg f ρ

/-- Corollary: any two correct, decisive oracles agree on whether the run answers `int`. -/
theorem runUW_int_iff_oracles (o₁ o₂ : ElemOracleFam) (h₁ : OracleCorrectAll o₁)
    (d₁ : OracleDecisive o₁) (h₂ : OracleCorrectAll o₂) (d₂ : OracleDecisive o₂) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (ρ : Realization T C L) :
    (∃ v logs roots, runUW o₁ T f = .int v logs roots) ↔
      ∃ v logs roots, runUW o₂ T f = .int v logs roots :=
  (runUW_int_iff_of_correct o₁ h₁ d₁ T hreg f ρ).symm.trans (runUW_int_iff_of_correct o₂ h₂ d₂ T hreg f ρ)

end Risch.P11b

#print axioms Risch.P11b.runUW_int_iff_of_correct
#print axioms Risch.P11b.runUW_int_iff_oracles
