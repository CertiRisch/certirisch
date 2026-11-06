import Risch

/-!
# The Phase 3 exit headlines, machine-checked against the signed-off texts (review L-3)

The headline texts signed off for the Phase 3 exit, copied verbatim, each proved by the
repository lemma it names (as `Test/P11bStatements.lean` does for P11b). If a repository headline
stops matching its signed-off text, this file stops compiling, and `scripts/check_lemma_map.py`
(check 3b) requires a `proved` row for each lemma.
- `risch_correct`: P0's combined headline (lead, 2026-10-30; ADR 0005 P0 and Appendix A),
  signed off for the exit 2026-11-05.
- `risch_unknown_iff`: Appendix L.4's `risch'_unknown_iff` with `risch` for `risch'`, promoted at
  the exit (2026-11-05): no `hT`, the right side about `runUW trueOracle`.
- `risch_unknown_sound`: U1 (a) without P11a's unused `hT` (Phase 3 exit review I-1, signed off
  2026-11-05); Appendix L.4's `risch'_unknown_sound` with `risch` for `risch'`.
- **ADR 0006's switch (2026-11-06):** `risch_unknown_iff` and `risch_unknown_sound` lose `hreg`
  (A3's fates H6, H5); `risch_correct` keeps it (Q2).
-/

open Risch Risch.Exp Risch.Run Risch.P11b
open scoped Differential

universe u

namespace Risch.Test.ExitStatements

/-- **Combined headline** (lead, 2026-10-30): on a regular tower, realizations
exist, and in every realization `risch`'s answer is correct. -/
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  (_root_.Risch.risch_correct T hreg f C)

theorem risch_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  (_root_.Risch.Exp.risch_unknown_iff T f qs hne h ρ)

theorem risch_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  (_root_.Risch.risch_unknown_sound T f qs hne h hno ρ)

end Risch.Test.ExitStatements
