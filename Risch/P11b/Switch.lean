import Risch.P11b.Spec.Headlines
import Risch.Run.Headline
import Risch.Run.UnknownIff
import Risch.Run.CitedUndecided
import Risch.Run.UnknownLocal

/-!
# P11b: `risch` switched to `risch'` (the run on every regular tower)

`risch` is now `risch'` (`runUW expFam`, its certificate checked). The previous body (P11a's run
`runU`) is `rischP11a`; on P11a towers the two agree (`risch_eq_rischP11a`: there `runUW` is
P11a's run, `runUW_of_logBelowExp`).

The headlines keep their signed-off statements, reproved for the switched `risch`:
* `risch_sound`, `risch_cited_undecided`: the P11b headlines (`risch'_sound`,
  `risch'_cited_undecided`), on every regular tower;
* `risch_unknown_sound`: from `risch'_unknown_sound`, on every regular tower (P11a's `hT`
  dropped at the Phase 3 exit review, signed off);
* `risch_unknown_iff` (2026-11-05: `risch'_unknown_iff` promoted, no `hT`), and the combined
  headline `risch_correct` (`exists_realization` and `risch_sound`), on every regular tower;
* `risch_ne_unknown_of_logTower`, `risch_correct_logTower`, `risch_unknown_local_imp`,
  `risch_unknown_local_iff` (P11a towers): from P11a's, by `risch_eq_rischP11a`;
* new, P11b's totality headline: `risch_ne_internal`.
-/

universe u

namespace Risch

open Risch.Run Risch.Exp Risch.P11b

/-- **The Risch algorithm** (P11b): the run on every tower (`runUW expFam`: P10's on log towers,
P11a's on P11a towers, the new log and exp steps elsewhere), the assembled S14′ certificate checked
by `checkTowerIntegral`; `undecided qs` becomes `unknown (parametricLogDeriv qs hne)`. Its meaning
is `risch_sound`, `risch_ne_internal`, `risch_unknown_sound`, `risch_unknown_iff`. -/
def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := risch' T f

theorem risch_eq_risch' {n : ℕ} (T : Tower n) (f : Lvl n) : risch T f = risch' T f := rfl

/-- **On P11a towers `risch` is P11a's `risch`.** -/
theorem risch_eq_rischP11a {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (f : Lvl n) :
    risch T f = rischP11a T f := by
  have e : runUW expFam T f = runU T f := runUW_of_logBelowExp expFam T hT f
  show risch' T f = rischP11a T f
  unfold risch' rischP11a
  rw [e]
  cases runU T f <;> rfl

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **Soundness** on regular towers (P0, as signed off). -/
theorem risch_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch T f).Holds ρ :=
  risch'_sound T hreg f ρ

/-- **The totality headline** (P11b, signed off as `risch'_ne_internal`): on a regular tower
`risch` never answers `notYetImplemented` or `internalError`. -/
theorem risch_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f ≠ .unknown .notYetImplemented ∧ risch T f ≠ .unknown .internalError :=
  risch'_ne_internal T hreg f

/-- **The `unknown` corollary** (U1 (a); on every regular tower: P11a's `hT` dropped, signed off
2026-11-05 at the Phase 3 exit review, I-1). -/
theorem risch_unknown_sound {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  risch'_unknown_sound T hreg f qs hne h hno ρ

/-- **Completeness on log towers** (P0, as signed off). -/
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := by
  rw [risch_eq_rischP11a T (Tower.isLogBelowExp_of_isLogTower T hT) f]
  exact rischP11a_ne_unknown_of_logTower T hT hreg f r

/-- **Headline for log towers** (P0, as signed off). -/
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T hreg f ρ,
    fun r => risch_ne_unknown_of_logTower T hT hreg f r⟩

/-- **The combined headline** (signed off 2026-11-05): on every regular tower, realizations exist
and in every realization `risch`'s answer holds. -/
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T hreg f ρ⟩

end Risch

namespace Risch.Exp

open Risch.Run Risch.P11b

/-- **Every cited question is one the run's oracle left undecided** (Appendix K, as signed off). -/
theorem risch_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=
  risch'_cited_undecided T f qs hne h

/-- **P11-iff on every regular tower** (signed off 2026-11-05: `risch'_unknown_iff` promoted,
without `hT`). On a regular tower, `∫ f` is elementary (new constants allowed, in any realization)
**iff** the run with every element-form consultation answered truthfully answers `int`. The
hypothesis `_h` (`risch` answered `unknown`, citing `qs`) is where the statement carries
information; the other answers are decided already (`risch_sound`). -/
theorem risch_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : risch T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  risch'_unknown_iff T hreg f qs hne _h ρ

/-- **The local corollary, implication form** (signed off, P11a towers). -/
theorem risch_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  rischP11a_unknown_local_imp T hT hreg f qs hne (by rwa [← risch_eq_rischP11a T hT f]) ρ

/-- **The local corollary** (signed off as A1, P11a towers). -/
theorem risch_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  rischP11a_unknown_local_iff T hT hreg f q hne (by rwa [← risch_eq_rischP11a T hT f]) hs htop ρ

end Risch.Exp
