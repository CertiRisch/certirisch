import Risch.B1.Run
import Risch.P11b.Spec.Headlines
import Risch.Run.UnknownLocal

/-!
# B1 (ADR 0007, signed off 2026-11-07): the headlines H-B1–H-B13 for `rischW` (stage P2)

First `rischB` on regular towers, as `risch'`'s (`Risch/P11b/Spec/Headlines.lean`) with `combFam`
and S6 (`combFam_correct`) in place of `expFam` and `expFam_correct_all`; then `rischW` on every
tower, as `rischV`'s (`Risch/Structure/Statements.lean`). The signed-off texts name `rischN`, the
switch (D7); here they are stated for `rischW` (`rischN T f := rischW T f`), and
`Test/Adr7Statements.lean` checks each against its signed-off text, with binders. The proofs of the
bridge, `isRegularTower_of_rischW_unknown`, H-B9 and H-B13 are the reviews' (attribution in each
docstring); H-B11 and H-B12 are the draft's; the rest are new here.
-/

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

/-- **`rischB` is complete on regular log towers**: the run never consults the oracle there
(`runUW_of_logBelowExp`, `runUWith_logTower`, both generic in the oracle). -/
theorem rischB_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    rischB T f ≠ .unknown r := by
  obtain ⟨h1, h2⟩ := runUW_total combFam combFam_correct T hreg f
  have hU : ∀ qs, runUW combFam T f ≠ .undecided qs := fun qs => by
    rw [runUW_of_logBelowExp combFam T (Tower.isLogBelowExp_of_isLogTower T hT) f]
    exact runUWith_logTower combFam T hT f qs
  unfold rischB
  cases hr : runUW combFam T f with
  | int v logs roots =>
    simp only [runUW_int_check combFam T f v logs roots hr, ↓reduceDIte]
    exact fun h => (nomatch h)
  | no => exact fun h => (nomatch h)
  | undecided qs => exact absurd hr (hU qs)
  | internalError => exact absurd hr h1
  | notYetImplemented => exact absurd hr h2

/-- `rischB` never answers `invalidTower`: no branch of it produces that answer (as
`risch'_ne_invalidTower`). -/
theorem rischB_ne_invalidTower {n : ℕ} (T : Tower n) (f : Lvl n) (w : TowerRelation T) :
    rischB T f ≠ .invalidTower w := by
  unfold rischB
  split
  · split
    · exact fun h => nomatch h
    · exact fun h => nomatch h
  · exact fun h => nomatch h
  · split
    · exact fun h => nomatch h
    · exact fun h => nomatch h
  · exact fun h => nomatch h
  · exact fun h => nomatch h

/-- **ADR 0006's H2 for `rischW`** (text of `rischV_invalidTower_iff` with `rischV` read as
`rischW`; signed off by the lead 2026-11-07, a gap in ADR 0007's fate table found at the switch):
`invalidTower` exactly on irregular towers. -/
theorem rischW_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischW T f = .invalidTower w) ↔ ¬ IsRegularTower T := by
  unfold rischW
  split
  · next hc =>
    have hT := (checkTower_regular_iff T).mp hc
    exact ⟨fun ⟨w, hw⟩ => absurd hw (rischB_ne_invalidTower T f w), fun h => absurd hT h⟩
  · next w _ => exact ⟨fun _ => w.not_isRegularTower, fun _ => ⟨w, rfl⟩⟩
  · next hc => exact absurd hc (checkTower_ne_failed T)

/-! ### The headlines for `rischW` (ADR 0007 H-B1–H-B13, signed off 2026-11-07). The signed-off
texts name `rischN`, the switch (D7, `rischN T f := rischW T f`); until the switch (P3) they are
stated here for `rischW`, and `Test/Adr7Statements.lean` checks each against its signed-off text. -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **H-B1** (`risch_sound`, text unchanged). -/
theorem rischW_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischW T f).Holds ρ := by
  unfold rischW
  split
  · next hc => exact rischB_sound T ((checkTower_regular_iff T).mp hc) f ρ
  · next w _ => exact w.not_isRegularTower
  · next hc => exact absurd hc (checkTower_ne_failed T)

/-- **H-B2** (`risch_ne_internal`, text unchanged). -/
theorem rischW_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischW T f ≠ .unknown .notYetImplemented ∧ rischW T f ≠ .unknown .internalError := by
  unfold rischW
  split
  · next hc => exact rischB_ne_internal T ((checkTower_regular_iff T).mp hc) f
  · exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  · next hc => exact absurd hc (checkTower_ne_failed T)

/-- **H-B3** (`risch_unknown_sound`, text unchanged). -/
theorem rischW_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischW T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  unfold rischW at h
  split at h
  · next hc => exact rischB_unknown_sound T ((checkTower_regular_iff T).mp hc) f qs hne h hno ρ
  · exact nomatch h
  · next hc => exact absurd hc (checkTower_ne_failed T)

/-- **H-B4** (`risch_ne_unknown_of_logTower`, text unchanged). -/
theorem rischW_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    rischW T f ≠ .unknown r := by
  unfold rischW
  split
  · next hc => exact rischB_ne_unknown_of_logTower T hT ((checkTower_regular_iff T).mp hc) f r
  · exact fun h => nomatch h
  · next hc => exact absurd hc (checkTower_ne_failed T)

/-- **H-B5** (`risch_correct_logTower`, text unchanged; keeps `hreg`). -/
theorem rischW_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischW T f).Holds ρ) ∧
    ∀ r, rischW T f ≠ .unknown r :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => rischW_sound T f ρ,
    fun r => rischW_ne_unknown_of_logTower T hT f r⟩

/-- **H-B6** (`risch_correct`, text unchanged; keeps `hreg`). -/
theorem rischW_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischW T f).Holds ρ :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => rischW_sound T f ρ⟩

/-- **H-B7** (C1 `risch_correct_of_check`, text unchanged). -/
theorem rischW_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischW T f).Holds ρ :=
  rischW_correct T ((checkTower_regular_iff T).mp hc) f C

/-- **H-B8** (C2 `risch_correct_logTower_of_check`, text unchanged). -/
theorem rischW_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischW T f).Holds ρ) ∧
    ∀ r, rischW T f ≠ .unknown r :=
  rischW_correct_logTower T hT ((checkTower_regular_iff T).mp hc) f C

/-- **The bridge for H-B11, H-B12** (resolves draft v1's "to check"): an `unknown` answer of the
switched algorithm comes from `rischW`'s regular branch, so the tower is regular
(`checkTower_regular_iff`, ADR 0006's S6) and the run with the combined family left exactly the
cited questions undecided. It must be stated **before** H-B9, which uses it (moved in v2). -/
theorem rischW_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : rischW T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW combFam T f = .undecided qs := by
  unfold rischW at h
  cases hc : checkTower T with
  | regular =>
    rw [hc] at h
    refine ⟨(checkTower_regular_iff T).mp hc, ?_⟩
    unfold rischB at h
    cases hr : runUW combFam T f with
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
  | relation w => rw [hc] at h; cases h
  | failed => rw [hc] at h; cases h

/-- **`Exp.isRegularTower_of_risch_unknown`'s text for `rischW`** (I-1's helper; kept, v3: review
L-1): **any** `unknown` answer (not only a cited one, so not through the bridge) means a regular
tower. By case analysis on `checkTower`, with `checkTower_ne_failed` for the `failed` branch.
**Proof adopted from the ADR 0007 re-review** (`MainCopy.lean`, `c_isReg`, by the reviewer). -/
theorem isRegularTower_of_rischW_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : rischW T f = .unknown r) : IsRegularTower T := by
  unfold rischW at h
  cases hc : checkTower T with
  | regular => exact (checkTower_regular_iff T).mp hc
  | relation w => rw [hc] at h; cases h
  | failed => exact absurd hc (checkTower_ne_failed T)

/-- **H-B9** (`Exp.risch_cited_undecided`, **text changed**: the run's oracle is now the combined
family, so every cited question is one **both** the shipped oracle and B1 left undecided; v1 named
`b1At` only). **Proof adopted from the ADR 0007 review** (`runUW_cited` plus the bridge), extended
to the combined family. -/
theorem rischW_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischW T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := by
  intro q hq
  exact combFam_undecided (runUW_cited combFam T f qs (rischW_unknown_runUW h).2 q hq)

/-- **H-B10** (`Exp.risch_unknown_iff`, text unchanged: its right side is the true-oracle run,
independent of the run's oracle). -/
theorem rischW_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : rischW T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  runUW_trueOracle_int_iff T (isRegularTower_of_rischW_unknown _h) f ρ

/-- **H-B11** (`Exp.risch_unknown_local_imp`, text unchanged: as amended by ADR 0006's I-1, without
`hreg`). **Proved here from S6** (`combFam_correct`): `runUW_of_logBelowExp` is generic in the
oracle, so on P11a towers `runUW combFam` is `runUWith combFam`, and `runUWith_local_imp` takes
any `OracleCorrect` family. -/
theorem rischW_unknown_local_imp {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischW T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good := by
  obtain ⟨hreg, hr⟩ := rischW_unknown_runUW h
  exact runUWith_local_imp combFam combFam_correct.toOracleCorrect T hT hreg f qs
    (by rw [← runUW_of_logBelowExp combFam T hT f]; exact hr) ρ

/-- **H-B12** (`Exp.risch_unknown_local_iff`, text unchanged: as amended by I-1, without `hreg`).
**Proved here from S6**, as H-B11, with `runUWith_local_iff`. -/
theorem rischW_unknown_local_iff {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : rischW T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good := by
  obtain ⟨hreg, hr⟩ := rischW_unknown_runUW h
  exact runUWith_local_iff combFam combFam_correct.toOracleCorrect T hT hreg f q
    (by rw [← runUW_of_logBelowExp combFam T hT f]; exact hr) hs htop ρ

/-- **H-B13** (replaces the lemma `risch_eq_risch'`): on a regular tower the algorithm is the run
with the combined family. (`risch_eq_rischP11a` is **retired**: on P11a towers B1 decides
questions P11a's heuristic leaves undecided, so the two runs differ; the local corollary no longer
needs it.) **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem rischW_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    rischW T f = rischB T f := by
  unfold rischW
  rw [(checkTower_regular_iff T).mpr hreg]

end Risch.B1
