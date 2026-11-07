import Risch.Structure.Statements

/-!
# The switch: `risch` checks the tower (ADR 0006 A3, 2026-11-06)

`risch` is now `rischV`: on an irregular tower it answers `invalidTower` with a new constant
(`checkTower`); otherwise it is the unchecked run `risch'` (H7). The v1 headlines carry over with
the fates ADR 0006 A3 signed off:
* **restated without `IsRegularTower`:** `risch_sound` (H1), `risch_ne_internal` (H3),
  `risch_ne_unknown_of_logTower` (H4), `risch_unknown_sound` (H5), `Exp.risch_unknown_iff` (H6);
* **kept, with `hreg`:** `risch_correct`, `risch_correct_logTower` (realizations need not exist for
  irregular towers: none over `ℚ̄`), and C1/C2 with `checkTower T = .regular`;
* **kept unchanged, re-proved:** `Exp.risch_cited_undecided`; `Exp.risch_unknown_local_imp`,
  `Exp.risch_unknown_local_iff` (later without `hreg`: an `unknown` answer implies regularity,
  ADR 0006 gating review I-1, lead 2026-11-07);
* **lemmas:** `risch_eq_risch'` (now H7, on regular towers), `risch_eq_rischP11a` (gains `hreg`).
-/

universe u

namespace Risch

open Risch.Run Risch.Exp Risch.P11b

/-- **The Risch algorithm** (since ADR 0006's switch): the tower check, then the run. On an
irregular tower it answers `invalidTower` with a new constant; on a regular tower it is `risch'`
(the run on every tower, `runUW expFam`, its certificate checked). Its meaning is `risch_sound`,
`rischV_invalidTower_iff` (H2), `risch_ne_internal`, `risch_unknown_sound`, `risch_unknown_iff`. -/
def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := rischV T f

/-- On a regular tower `risch` is the unchecked run (H7). -/
theorem risch_eq_risch' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f = risch' T f :=
  rischV_eq_risch T hreg f

/-- **On regular P11a towers `risch` is P11a's `risch`.** -/
theorem risch_eq_rischP11a {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) : risch T f = rischP11a T f :=
  (risch_eq_risch' T hreg f).trans (risch'_eq_rischP11a T hT f)

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **Soundness**, on every tower (H1). -/
theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (risch T f).Holds ρ :=
  rischV_sound T f ρ

/-- **The totality headline** (H3): `risch` never answers `notYetImplemented` or
`internalError`, on any tower. -/
theorem risch_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    risch T f ≠ .unknown .notYetImplemented ∧ risch T f ≠ .unknown .internalError :=
  rischV_ne_internal T f

/-- **The `unknown` corollary** (U1 (a)), on every tower (H5). -/
theorem risch_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  rischV_unknown_sound T f qs hne h hno ρ

/-- **Completeness on log towers** (H4): never `unknown`, on any log tower. -/
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r :=
  rischV_ne_unknown_of_logTower T hT f r

/-- **Headline for log towers** (P0, as signed off; keeps `hreg`). -/
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T f ρ,
    fun r => risch_ne_unknown_of_logTower T hT f r⟩

/-- **The combined headline** (signed off 2026-11-05; keeps `hreg`): on every regular tower,
realizations exist and in every realization `risch`'s answer holds. -/
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T f ρ⟩

/-- **C1 (v3).** `risch_correct` with the hypothesis `checkTower T = .regular` in place of
`IsRegularTower T` (by S6). Stated on `risch`, which since the switch is `rischV`. The hypothesis is decided by `decide +kernel` on towers of up to 2 levels only (v4,
review M-1). -/
theorem risch_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  risch_correct T ((checkTower_regular_iff T).mp hc) f C

/-- **C2 (v3).** `risch_correct_logTower` with `checkTower T = .regular` in place of
`IsRegularTower T`. -/
theorem risch_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  risch_correct_logTower T hT ((checkTower_regular_iff T).mp hc) f C

end Risch

namespace Risch.Exp

open Risch.Run Risch.P11b

/-- **Every cited question is one the run's oracle left undecided** (Appendix K, as signed off). -/
theorem risch_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := by
  change rischV T f = _ at h
  unfold rischV at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · exact risch'_cited_undecided T f qs hne h

/-- **P11-iff on every tower** (H6; signed off 2026-11-05 without `hT`, and since ADR 0006's
switch without `hreg`). `∫ f` is elementary (new constants allowed, in any realization) **iff** the
run with every element-form consultation answered truthfully answers `int`. -/
theorem risch_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : risch T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  rischV_unknown_iff T f qs hne _h ρ

/-- On an irregular tower `risch` never answers `unknown` (H2): it answers `invalidTower`. -/
theorem isRegularTower_of_risch_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : risch T f = .unknown r) : IsRegularTower T := by
  by_contra hreg
  obtain ⟨w, hw⟩ := (rischV_invalidTower_iff T f).mpr hreg
  change rischV T f = _ at h
  rw [hw] at h
  exact nomatch h

/-- **The local corollary, implication form** (signed off, P11a towers; `hreg` dropped after ADR
0006's switch, lead 2026-11-07, gating review I-1: an `unknown` answer implies regularity). -/
theorem risch_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  have hreg := isRegularTower_of_risch_unknown h
  rischP11a_unknown_local_imp T hT hreg f qs hne (by rwa [← risch_eq_rischP11a T hT hreg f]) ρ

/-- **The local corollary** (signed off as A1, P11a towers; `hreg` dropped after ADR 0006's
switch, lead 2026-11-07, gating review I-1). -/
theorem risch_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  have hreg := isRegularTower_of_risch_unknown h
  rischP11a_unknown_local_iff T hT hreg f q hne (by rwa [← risch_eq_rischP11a T hT hreg f]) hs htop ρ

end Risch.Exp
