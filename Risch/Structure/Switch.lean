import Risch.Structure.Statements
import Risch.B1.Headlines

/-!
# The switch: `risch` checks the tower, then runs with the combined oracle (ADR 0007 P3)

`risch` is now `rischW` (ADR 0007 D7, signed off 2026-11-07): on an irregular tower it answers
`invalidTower` with a new constant (`checkTower`, ADR 0006); otherwise it is `rischB`, the run on
every tower with the **combined family** `combFam` (the shipped oracle's answer where it decides,
B1's otherwise: ADR 0007 D4c), its certificate checked (H-B13, `risch_eq_rischB`). So `unknown`
cites only questions that **both** the shipped heuristic (Bronstein §7.3) and B1 (integration one
level down) left undecided (H-B9, `Exp.risch_cited_undecided`). Before ADR 0007, `risch` was
`rischV` (ADR 0006's switch, 2026-11-06), whose run used the shipped oracle alone; `rischV`,
`risch'` and their statements stay, unchanged.

The headlines keep their signed-off texts (ADR 0007's fate table) and are proved from the
`rischW_*` lemmas (`Risch/B1/Headlines.lean`):
* **unchanged:** `risch_sound` (H-B1), `risch_ne_internal` (H-B2), `risch_unknown_sound` (H-B3),
  `risch_ne_unknown_of_logTower` (H-B4), `risch_correct_logTower` and `risch_correct` (H-B5, H-B6,
  with `hreg`), C1/C2 (H-B7, H-B8), `Exp.risch_unknown_iff` (H-B10), the local corollary
  `Exp.risch_unknown_local_imp`/`_iff` (H-B11, H-B12, without `hreg`),
  `Exp.isRegularTower_of_risch_unknown`;
* **changed text:** `Exp.risch_cited_undecided` (H-B9: both oracles left each cited question
  undecided);
* **new:** `risch_eq_rischB` (H-B13, replacing `risch_eq_risch'`) and the bridge
  `Exp.risch_unknown_runUW`; **retired:** `risch_eq_rischP11a` (false after the switch: B1 decides
  questions P11a's heuristic leaves undecided).
-/

universe u

namespace Risch

open Risch.Run Risch.Exp Risch.P11b Risch.B1

/-- **The Risch algorithm** (since ADR 0007's switch, D7): the tower check, then the run with the
combined family. On an irregular tower it answers `invalidTower` with a new constant; on a regular
tower it is `rischB` (`runUW combFam`, its certificate checked; H-B13). Its meaning is
`risch_sound`, `risch_ne_internal`, `risch_unknown_sound`, `risch_unknown_iff`,
`risch_cited_undecided`. -/
def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := rischW T f

/-- **H-B13** (replaces the lemma `risch_eq_risch'`): on a regular tower the algorithm is the run
with the combined family. -/
theorem risch_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f = rischB T f :=
  rischW_eq_rischB T hreg f

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **Soundness**, on every tower (H1; ADR 0007 H-B1). -/
theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (risch T f).Holds ρ :=
  rischW_sound T f ρ

/-- **The totality headline** (H3; ADR 0007 H-B2): `risch` never answers `notYetImplemented` or
`internalError`, on any tower. -/
theorem risch_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    risch T f ≠ .unknown .notYetImplemented ∧ risch T f ≠ .unknown .internalError :=
  rischW_ne_internal T f

/-- **The `unknown` corollary** (U1 (a)), on every tower (H5; ADR 0007 H-B3). -/
theorem risch_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  rischW_unknown_sound T f qs hne h hno ρ

/-- **Completeness on log towers** (H4; ADR 0007 H-B4): never `unknown`, on any log tower. -/
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r :=
  rischW_ne_unknown_of_logTower T hT f r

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
`IsRegularTower T` (by S6). Stated on `risch`, which since ADR 0007's switch is `rischW`. The hypothesis is decided by `decide +kernel` on towers of up to 2 levels only (v4,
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

open Risch.Run Risch.P11b Risch.B1

/-- **The bridge** (ADR 0007, signed off as a helper): an `unknown` answer citing questions comes
from the regular branch, so the tower is regular, and the run with the combined family left exactly
the cited questions undecided. -/
theorem risch_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW combFam T f = .undecided qs :=
  rischW_unknown_runUW h

/-- **On an irregular tower `risch` never answers `unknown`** (ADR 0006 gating review I-1; ADR 0007:
re-proved for `rischW`, by case analysis on `checkTower`). -/
theorem isRegularTower_of_risch_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : risch T f = .unknown r) : IsRegularTower T :=
  isRegularTower_of_rischW_unknown h

/-- **Every cited question is one both oracles left undecided** (ADR 0007 H-B9, **changed text**:
the run's oracle is the combined family, so each cited question is one the shipped oracle
`expLogDerivX` **and** B1 (`b1At`) left undecided; before ADR 0007 the text named `expLogDerivX`
only, Appendix K). -/
theorem risch_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=
  rischW_cited_undecided T f qs hne h

/-- **P11-iff on every tower** (H6; signed off 2026-11-05 without `hT`, and since ADR 0006's
switch without `hreg`; ADR 0007 H-B10, text unchanged). `∫ f` is elementary (new constants
allowed, in any realization) **iff** the run with every element-form consultation answered
truthfully answers `int`. -/
theorem risch_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : risch T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  rischW_unknown_iff T f qs hne _h ρ

/-- **The local corollary, implication form** (signed off, P11a towers; `hreg` dropped after ADR
0006's switch, lead 2026-11-07, gating review I-1; ADR 0007 H-B11: re-proved through the bridge,
with S6). -/
theorem risch_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  rischW_unknown_local_imp T hT f qs hne h ρ

/-- **The local corollary** (signed off as A1, P11a towers; `hreg` dropped after ADR 0006's
switch, lead 2026-11-07, gating review I-1; ADR 0007 H-B12: re-proved through the bridge, with
S6). -/
theorem risch_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  rischW_unknown_local_iff T hT f q hne h hs htop ρ

end Risch.Exp
