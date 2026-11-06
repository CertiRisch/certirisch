import Risch.Structure.Descent

/-!
# ADR 0006's signed-off statements (S0a–S7, S6b, S6c, H1–H7, C1, C2)

Moved from the signed-off ADR 0006 draft v4 (Appendix A) unchanged. All end in `sorry` except
S6b, C1 and C2, which follow from the others. Branch `structure-descent` only: `sorry` never
reaches `main` (rule 2).
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

universe u

namespace Risch

/-! ## Statements for sign-off -/

section Headlines

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S0a.** `wᵢ` is the derivative of `θᵢ`. -/
theorem Tower.D_theta {n : ℕ} (T : Tower n) (i : Fin n) : T.D (T.theta i) = T.w i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [Tower.theta, Tower.w, Fin.lastCases_last, Tower.D_log_t]
      | exp b =>
        simp only [Tower.theta, Tower.w, Fin.lastCases_last, Tower.D_up]
    · cases s <;> simp only [Tower.theta, Tower.w, Fin.lastCases_castSucc, Tower.D_up, ih]

/-- **S0b.** `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0`. -/
theorem Tower.rad_spec {n : ℕ} (T : Tower n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [Tower.rad, Tower.w, Fin.lastCases_last, Tower.D_up, ← map_mul]
        exact ⟨(map_ne_zero _).mpr hu, by rw [div_mul_cancel₀ _ hu]⟩
      | exp b =>
        simp only [Tower.rad, Tower.w, Fin.lastCases_last, Tower.D_exp_t]
        exact ⟨Lvl.t_ne_zero _, trivial⟩
    · obtain ⟨h0, h1⟩ := ih j
      cases s <;>
        simp only [Tower.rad, Tower.w, Fin.lastCases_castSucc, Tower.D_up, h1, map_mul] <;>
        exact ⟨(map_ne_zero _).mpr h0, trivial⟩

/-- **S1 (Thm 9.3.1, p.283, radical form, constants ℚ; by tower descent).** On a regular tower,
if `N·Dv = Du/u` with `N ≠ 0`, then `v + Σ rᵢθᵢ ∈ ℚ` for some `r ∈ ℚⁿ`. (v4: no `u ≠ 0`; at
`u = 0`, `Du/u = 0`, so `v ∈ ℚ` by regularity and `r = 0` works; v3 review I-1.) -/
theorem structure_radical {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta = (q : Lvl n) := by
  induction T generalizing N with
  | base =>
    obtain ⟨q, hq⟩ := base_descent N hN v u h
    refine ⟨Fin.elim0, q, ?_⟩
    rw [hq]
    simp [combQ]
  | snoc T s ih =>
    have hT' : IsRegularTower T := IsRegularTower.of_snoc hT
    cases s with
    | exp b =>
      obtain ⟨v₀, w, e, hv, -, -, heq⟩ := exp_step_descent T b hT N hN v u h
      obtain ⟨r, q, hrq⟩ := ih hT' N hN _ w heq
      refine ⟨Fin.snoc r (-((e : ℚ) / N)), q, ?_⟩
      rw [combQ_snoc_theta, Tower.theta_last_exp, hv, ← map_ratCast Lvl.up q, ← hrq]
      simp only [map_add, map_sub, map_mul, map_ratCast]
      push_cast
      ring
    | log u0 hu0 =>
      obtain ⟨c, v₀, u₁, hv, -, -, heq⟩ := log_step_descent T u0 hu0 hT N hN v u h
      have hM : ((c.den : ℤ) * N) ≠ 0 := mul_ne_zero (by exact_mod_cast c.den_nz) hN
      obtain ⟨r, q, hrq⟩ := ih hT' _ hM v₀ _ heq
      refine ⟨Fin.snoc r (-c), q, ?_⟩
      rw [combQ_snoc_theta, Tower.theta_last_log, hv, ← map_ratCast Lvl.up q, ← hrq]
      simp only [map_add]
      push_cast
      ring

/-- **S2 (Cor. 9.3.1 (i), p.284, on towers).** On a regular tower, `u′/u` is a derivative iff it is
a ℚ-combination of the `wᵢ`. (v4: no `u ≠ 0`; at `u = 0` both sides hold, with `v = 0` and
`r = 0`; v3 review I-1.) -/
theorem logDeriv_isDeriv_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (u : Lvl n) :
    (∃ v : Lvl n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQ r T.w := sorry

/-- **S3 (Cor. 9.3.1 (ii), p.284, on towers).** On a regular tower, `b′` is the logarithmic
derivative of a radical iff it is a ℚ-combination of the `wᵢ`. -/
theorem deriv_isLogDerivRadical_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (b : Lvl n) :
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQ r T.w := sorry

/-- **S4.** The rows of `flatQ` are exactly the ℚ-relations of the family. -/
theorem flatQ_spec (k : ℕ) {m : ℕ} (v : Fin m → Lvl k) (r : Fin m → ℚ) :
    combQ r v = 0 ↔ ∀ row ∈ flatQ k v, ∑ j, r j * row j = 0 := sorry

/-- **S5.** `spanQ` is exact, on every level. -/
theorem spanQ_spec {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) :
    (∀ r, spanQ g f = some r → combQ r g = f) ∧
    (spanQ g f = none → ∀ r : Fin m → ℚ, combQ r g ≠ f) := sorry

/-- **S6a.** One step, over a regular tower: `regular` iff the extended tower is regular, and never
`failed`. (Over an irregular tower the answer says nothing; `checkTower` never asks then.) -/
theorem stepCheck_spec {k : ℕ} (T : Tower k) (hT : IsRegularTower T) (s : Step k) :
    (stepCheck T s = .regular ↔ IsRegularTower (T.snoc s)) ∧ stepCheck T s ≠ .failed := sorry

/-- **S6.** The check answers `regular` exactly on regular towers. -/
theorem checkTower_regular_iff {n : ℕ} (T : Tower n) :
    checkTower T = .regular ↔ IsRegularTower T := sorry

/-- **S7.** The check never fails. -/
theorem checkTower_ne_failed {n : ℕ} (T : Tower n) : checkTower T ≠ .failed := sorry

/-- **S6c (v3).** The step logic accepts exactly correct span witnesses, on **any** tower: it
answers `relation` on `some r` iff `Σ rᵢwᵢ` is the step's target. So a forged `r` gives `failed`
(rule 9b), never `relation`. -/
theorem stepFrom_relation_iff {k : ℕ} (T : Tower k) (s : Step k) (r : Fin k → ℚ) :
    (∃ w, stepFrom T s (some r) = .relation w) ↔ combQ r T.w = stepTarget T s := sorry

/-- ADR 0005's `Option`-valued view of the check (S13's signed-off signature). -/
def TowerCheck.toOption {n : ℕ} {T : Tower n} : TowerCheck T → Option (TowerRelation T)
  | .relation w => some w
  | _ => none

/-- **S6b (v3).** ADR 0005's signed-off `checkTower_eq_none_iff`, verbatim up to `toOption`. It
follows from S6 and S7 (proved here from them, no `sorry` of its own). -/
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    (checkTower T).toOption = none ↔ IsRegularTower T := by
  rw [← checkTower_regular_iff]
  have hf := checkTower_ne_failed T
  cases h : checkTower T with
  | regular => simp [TowerCheck.toOption]
  | relation w => simp [TowerCheck.toOption]
  | failed => exact absurd h hf

/-- `checkTower T = .regular` is decidable. C1/C2's hypothesis can be discharged by
`decide +kernel` on towers of up to 2 levels (measured: 2–21 s, up to 7.1 GB); it fails on 3-level
towers, and plain `decide` never works (v3 review M-1). -/
instance TowerCheck.decEqRegular {n : ℕ} {T : Tower n} (c : TowerCheck T) :
    Decidable (c = .regular) :=
  match c with
  | .regular => isTrue rfl
  | .relation _ => isFalse (fun h => by cases h)
  | .failed => isFalse (fun h => by cases h)

/-- **H1 (`risch_sound` without `IsRegularTower`).** Every answer holds in every realization. -/
theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischV T f).Holds ρ := sorry

/-- **H2.** `invalidTower` exactly on irregular towers. -/
theorem rischV_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischV T f = .invalidTower w) ↔ ¬ IsRegularTower T := sorry

/-- **H3 (`risch_ne_internal` without `IsRegularTower`).** -/
theorem rischV_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischV T f ≠ .unknown .notYetImplemented ∧ rischV T f ≠ .unknown .internalError := sorry

/-- **H4 (`risch_ne_unknown_of_logTower` without `IsRegularTower`).** -/
theorem rischV_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n)
    (r : UnknownReason T) : rischV T f ≠ .unknown r := sorry

/-- **H5 (`risch_unknown_sound` without `IsRegularTower`).** -/
theorem rischV_unknown_sound {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **H6 (`risch_unknown_iff` without `IsRegularTower`).** -/
theorem rischV_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

/-- **H7.** On a regular tower `rischV` is `risch` (so every v1 headline carries over). -/
theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
    rischV T f = risch T f := sorry

end Headlines

/-- **C1 (v3).** `risch_correct` with the hypothesis `checkTower T = .regular` in place of
`IsRegularTower T` (by S6). Stated on `risch`; at the switch `risch` becomes `rischV`, which equals
it here (H7). The hypothesis is decided by `decide +kernel` on towers of up to 2 levels only (v4,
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
