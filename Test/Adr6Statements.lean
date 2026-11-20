import Risch.StructureK.Statements

/-!
# ADR 0006's signed-off statements, machine-checked against the repository (Part A)

Every `theorem` of ADR 0006 Appendix A (draft v4, signed off 2026-11-06, which already records the
`hz` removals of v3 and the `hu` removals of v4; H7 with the text change signed off at the switch,
2026-11-06: `rischV T f = risch' T f`) and Appendix C (the T0–T2 stage statements, draft
v5 `b095036`, signed off 2026-11-06), its statement copied verbatim, each proved by the
repository lemma of the same name. The docstrings are the ADR's (`denL_pos` has none there), except
`RatFn.ofPoly_isReduced`'s, which is reworded for the placeholder-proof scan. Docstrings are not compared with
the repository's; the differences are listed in ADR 0006, "Docstrings that differ from the
signed-off text". Each proof is the bare lemma, so the copy's type must match the
repository's **exactly**, binder order included, not merely imply it. If a repository statement
drifts from its signed-off text, this file stops compiling. `scripts/test_adr6_statements.py`
checks that perturbed copies fail (the negative control), and `scripts/check_lemma_map.py` (check
3b) requires a `proved` lemma-map row for each lemma.

Also here: the local corollary as amended by I-1 (signed off 2026-11-07: no `hreg`).

Not covered here: the signed-off *definitions* (D1–D4), which `Test/StructureCheck.lean` exercises;
the stage statements' docstrings, which gained the lead's optional `hN`/`hreg` remarks.
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

universe u

namespace Risch.Test.Adr6Statements

theorem denL_pos {m : ℕ} (r : Fin m → ℚ) : 0 < denL r :=
  (_root_.Risch.denL_pos r)

example : type_of% @denL_pos = type_of% @_root_.Risch.denL_pos := rfl

/-- A polynomial over denominator `1` is reduced (obligation; a placeholder in the draft). -/
theorem RatFn.ofPoly_isReduced {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    (RatFn.ofPoly p).IsReduced :=
  (_root_.Risch.RatFn.ofPoly_isReduced p)

example : type_of% @RatFn.ofPoly_isReduced = type_of% @_root_.Risch.RatFn.ofPoly_isReduced := rfl

/-- **S0d.** The witness is `tᴺ/z`. (v3: no `z ≠ 0`. At `z = 0` both sides are `0`: `0⁻¹ = 0`,
`monomial N 0 = 0`, and `tᴺ/0 = 0`; `#guard`ed below.) -/
theorem expWitness_eq {k : ℕ} (N : ℕ) (z : Lvl k) :
    expWitness N z = Lvl.t k ^ N / Lvl.up z :=
  (_root_.Risch.expWitness_eq N z)

example : type_of% @expWitness_eq = type_of% @_root_.Risch.expWitness_eq := rfl

/-- **S0c.** If `N·b′ = z′/z` one level down, then `tᴺ/z` is a constant of `T.snoc (exp b)`.
(Used inside `stepFrom`; review L-2. v3: no `z ≠ 0`; at `z = 0` the witness is `0` by S0d.) -/
theorem D_expWitness_eq_zero {k : ℕ} (T : Tower k) (b : Lvl k) (N : ℕ) (z : Lvl k)
    (h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitness N z) = 0 :=
  (_root_.Risch.D_expWitness_eq_zero T b N z h)

example : type_of% @D_expWitness_eq_zero = type_of% @_root_.Risch.D_expWitness_eq_zero := rfl

/-- **S0e.** The exp witness is not rational: `tᴺ = up(q·z)` is impossible for `N ≠ 0`
(transcendence of `t`; `t_zpow_ne_up`, now `private` in `Risch/Tower/RegularIff.lean`, made
public), and `tᴺ/z ≠ 0` for `z ≠ 0`. This is `stepFrom`'s exp-branch `not_rat` obligation (v3). -/
theorem expWitness_not_rat {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : Lvl k) (hz : z ≠ 0) (q : ℚ) :
    expWitness N z ≠ (q : Lvl (k + 1)) :=
  (_root_.Risch.expWitness_not_rat N hN z hz q)

example : type_of% @expWitness_not_rat = type_of% @_root_.Risch.expWitness_not_rat := rfl

section Headlines

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S0a.** `wᵢ` is the derivative of `θᵢ`. -/
theorem Tower.D_theta {n : ℕ} (T : Tower n) (i : Fin n) : T.D (T.theta i) = T.w i :=
  (_root_.Risch.Tower.D_theta T i)

example : type_of% @Tower.D_theta = type_of% @_root_.Risch.Tower.D_theta := rfl

/-- **S0b.** `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0`. -/
theorem Tower.rad_spec {n : ℕ} (T : Tower n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i :=
  (_root_.Risch.Tower.rad_spec T i)

example : type_of% @Tower.rad_spec = type_of% @_root_.Risch.Tower.rad_spec := rfl

/-- **T0: the exp step** (open risk 3). Over a regular `T.snoc (exp b)`: `v` lies in the level
below, `u` is `w·tᵉ` up to the lift, and `v₀ − (e/N)·b` satisfies S1's hypothesis one level down
**with the same `N`** and `u₀ = w`. In S1's induction, `r_n = −e/N`. -/
theorem exp_step_descent {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.exp b)).D v = (T.snoc (.exp b)).D u / u) :
    ∃ (v₀ w : Lvl n) (e : ℤ), v = Lvl.up v₀ ∧ w ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up w * Lvl.t n ^ e) ∧
      (N : Lvl n) * T.D (v₀ - (((e : ℚ) / N : ℚ) : Lvl n) * b) = T.D w / w :=
  (_root_.Risch.exp_step_descent T b hreg N hN v u h)

example : type_of% @exp_step_descent = type_of% @_root_.Risch.exp_step_descent := rfl

/-- **T1: the log step, tracked** (open risk 1). Over a regular `T.snoc (log u0)`: `v = c·t + v₀`
with `c ∈ ℚ`, `u` lies in the level below, and `v₀` satisfies S1's hypothesis one level down
**with `N` multiplied by `c`'s denominator** (`M = c.den·N`) and `u₀ = u₁^{c.den}·u0^{−N·c.num}`.
In S1's induction, `r_n = −c`. -/
theorem log_step_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.log u0 hu0)).D v = (T.snoc (.log u0 hu0)).D u / u) :
    ∃ (c : ℚ) (v₀ u₁ : Lvl n), v = (c : Lvl (n + 1)) * Lvl.t n + Lvl.up v₀ ∧ u₁ ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up u₁) ∧
      ((((c.den : ℤ) * N : ℤ)) : Lvl n) * T.D v₀ =
        T.D (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) /
          (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) :=
  (_root_.Risch.log_step_descent T u0 hu0 hreg N hN v u h)

example : type_of% @log_step_descent = type_of% @_root_.Risch.log_step_descent := rfl

/-- **T2: the θ bookkeeping** (open risk 2). The top sum splits into the lifted sum below and the
top step's term; `(T.snoc s).theta (Fin.last n)` is `t` for a log step and `up b` for an exp step
(by definition). -/
theorem combQ_snoc_theta {n : ℕ} (T : Tower n) (s : Step n) (r : Fin n → ℚ) (c : ℚ) :
    combQ (Fin.snoc r c : Fin (n + 1) → ℚ) (T.snoc s).theta =
      Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) :=
  (_root_.Risch.combQ_snoc_theta T s r c)

example : type_of% @combQ_snoc_theta = type_of% @_root_.Risch.combQ_snoc_theta := rfl

/-- **S1 (Thm 9.3.1, p.283, radical form, constants ℚ; by tower descent).** On a regular tower,
if `N·Dv = Du/u` with `N ≠ 0`, then `v + Σ rᵢθᵢ ∈ ℚ` for some `r ∈ ℚⁿ`. (v4: no `u ≠ 0`; at
`u = 0`, `Du/u = 0`, so `v ∈ ℚ` by regularity and `r = 0` works; v3 review I-1.) -/
theorem structure_radical {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta = (q : Lvl n) :=
  (_root_.Risch.structure_radical T hT N hN v u h)

example : type_of% @structure_radical = type_of% @_root_.Risch.structure_radical := rfl

/-- **S2 (Cor. 9.3.1 (i), p.284, on towers).** On a regular tower, `u′/u` is a derivative iff it is
a ℚ-combination of the `wᵢ`. (v4: no `u ≠ 0`; at `u = 0` both sides hold, with `v = 0` and
`r = 0`; v3 review I-1.) -/
theorem logDeriv_isDeriv_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (u : Lvl n) :
    (∃ v : Lvl n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQ r T.w :=
  (_root_.Risch.logDeriv_isDeriv_iff T hT u)

example : type_of% @logDeriv_isDeriv_iff = type_of% @_root_.Risch.logDeriv_isDeriv_iff := rfl

/-- **S3 (Cor. 9.3.1 (ii), p.284, on towers).** On a regular tower, `b′` is the logarithmic
derivative of a radical iff it is a ℚ-combination of the `wᵢ`. -/
theorem deriv_isLogDerivRadical_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (b : Lvl n) :
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQ r T.w :=
  (_root_.Risch.deriv_isLogDerivRadical_iff T hT b)

example : type_of% @deriv_isLogDerivRadical_iff = type_of% @_root_.Risch.deriv_isLogDerivRadical_iff := rfl

/-- **S4.** The rows of `flatQ` are exactly the ℚ-relations of the family. -/
theorem flatQ_spec (k : ℕ) {m : ℕ} (v : Fin m → Lvl k) (r : Fin m → ℚ) :
    combQ r v = 0 ↔ ∀ row ∈ flatQ k v, ∑ j, r j * row j = 0 :=
  (_root_.Risch.flatQ_spec k v r)

example : type_of% @flatQ_spec = type_of% @_root_.Risch.flatQ_spec := rfl

/-- **S5.** `spanQ` is exact, on every level. -/
theorem spanQ_spec {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) :
    (∀ r, spanQ g f = some r → combQ r g = f) ∧
    (spanQ g f = none → ∀ r : Fin m → ℚ, combQ r g ≠ f) :=
  (_root_.Risch.spanQ_spec g f)

example : type_of% @spanQ_spec = type_of% @_root_.Risch.spanQ_spec := rfl

/-- **S6a.** One step, over a regular tower: `regular` iff the extended tower is regular, and never
`failed`. (Over an irregular tower the answer says nothing; `checkTower` never asks then.) -/
theorem stepCheck_spec {k : ℕ} (T : Tower k) (hT : IsRegularTower T) (s : Step k) :
    (stepCheck T s = .regular ↔ IsRegularTower (T.snoc s)) ∧ stepCheck T s ≠ .failed :=
  (_root_.Risch.stepCheck_spec T hT s)

example : type_of% @stepCheck_spec = type_of% @_root_.Risch.stepCheck_spec := rfl

/-- **S6.** The check answers `regular` exactly on regular towers. -/
theorem checkTower_regular_iff {n : ℕ} (T : Tower n) :
    checkTower T = .regular ↔ IsRegularTower T :=
  (_root_.Risch.checkTower_regular_iff T)

example : type_of% @checkTower_regular_iff = type_of% @_root_.Risch.checkTower_regular_iff := rfl

/-- **S7.** The check never fails. -/
theorem checkTower_ne_failed {n : ℕ} (T : Tower n) : checkTower T ≠ .failed :=
  (_root_.Risch.checkTower_ne_failed T)

example : type_of% @checkTower_ne_failed = type_of% @_root_.Risch.checkTower_ne_failed := rfl

/-- **S6c (v3).** The step logic accepts exactly correct span witnesses, on **any** tower: it
answers `relation` on `some r` iff `Σ rᵢwᵢ` is the step's target. So a forged `r` gives `failed`
(rule 9b), never `relation`. -/
theorem stepFrom_relation_iff {k : ℕ} (T : Tower k) (s : Step k) (r : Fin k → ℚ) :
    (∃ w, stepFrom T s (some r) = .relation w) ↔ combQ r T.w = stepTarget T s :=
  (_root_.Risch.stepFrom_relation_iff T s r)

example : type_of% @stepFrom_relation_iff = type_of% @_root_.Risch.stepFrom_relation_iff := rfl

/-- **S6b (v3).** ADR 0005's signed-off `checkTower_eq_none_iff`, verbatim up to `toOption`. It
follows from S6 and S7 (proved here from them). -/
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    (checkTower T).toOption = none ↔ IsRegularTower T :=
  (_root_.Risch.checkTower_eq_none_iff T)

example : type_of% @checkTower_eq_none_iff = type_of% @_root_.Risch.checkTower_eq_none_iff := rfl

/-- **H1 (`risch_sound` without `IsRegularTower`).** Every answer holds in every realization. -/
theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischV T f).Holds ρ :=
  (_root_.Risch.rischV_sound T f ρ)

example : type_of% @rischV_sound.{u} = type_of% @_root_.Risch.rischV_sound.{u} := rfl

/-- **H2.** `invalidTower` exactly on irregular towers. -/
theorem rischV_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischV T f = .invalidTower w) ↔ ¬ IsRegularTower T :=
  (_root_.Risch.rischV_invalidTower_iff T f)

example : type_of% @rischV_invalidTower_iff = type_of% @_root_.Risch.rischV_invalidTower_iff := rfl

/-- **H3 (`risch_ne_internal` without `IsRegularTower`).** -/
theorem rischV_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischV T f ≠ .unknown .notYetImplemented ∧ rischV T f ≠ .unknown .internalError :=
  (_root_.Risch.rischV_ne_internal T f)

example : type_of% @rischV_ne_internal = type_of% @_root_.Risch.rischV_ne_internal := rfl

/-- **H4 (`risch_ne_unknown_of_logTower` without `IsRegularTower`).** -/
theorem rischV_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n)
    (r : UnknownReason T) : rischV T f ≠ .unknown r :=
  (_root_.Risch.rischV_ne_unknown_of_logTower T hT f r)

example : type_of% @rischV_ne_unknown_of_logTower = type_of% @_root_.Risch.rischV_ne_unknown_of_logTower := rfl

/-- **H5 (`risch_unknown_sound` without `IsRegularTower`).** -/
theorem rischV_unknown_sound {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  (_root_.Risch.rischV_unknown_sound T f qs hne h hno ρ)

example : type_of% @rischV_unknown_sound.{u} = type_of% @_root_.Risch.rischV_unknown_sound.{u} := rfl

/-- **H6 (`risch_unknown_iff` without `IsRegularTower`).** -/
theorem rischV_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  (_root_.Risch.rischV_unknown_iff T f qs hne h ρ)

example : type_of% @rischV_unknown_iff.{u} = type_of% @_root_.Risch.rischV_unknown_iff.{u} := rfl

/-- **H7.** On a regular tower `rischV` is `risch` (so every v1 headline carries over). -/
theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
    rischV T f = risch' T f :=
  (_root_.Risch.rischV_eq_risch T hT f)

example : type_of% @rischV_eq_risch = type_of% @_root_.Risch.rischV_eq_risch := rfl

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
  (_root_.Risch.risch_correct_of_check T hc f C)

example : type_of% @risch_correct_of_check.{u} = type_of% @_root_.Risch.risch_correct_of_check.{u} := rfl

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
  (_root_.Risch.risch_correct_logTower_of_check T hT hc f C)

example : type_of% @risch_correct_logTower_of_check.{u} = type_of% @_root_.Risch.risch_correct_logTower_of_check.{u} := rfl

/-! ### I-1 (signed off 2026-11-07, after the switch): the local corollary without `hreg`

ADR 0005's signed-off texts (P11-iff status 2, A1) with `(hreg : IsRegularTower T)` removed; an
`unknown` answer implies regularity (H2). -/

/-- **The local corollary, implication form** (P11a towers; I-1: no `hreg`). -/
theorem risch_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  (_root_.Risch.Exp.risch_unknown_local_imp T hT f qs hne h ρ)

example : type_of% @risch_unknown_local_imp.{u} =
    type_of% @_root_.Risch.Exp.risch_unknown_local_imp.{u} := rfl

/-- **The local corollary** (P11a towers; I-1: no `hreg`). -/
theorem risch_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  (_root_.Risch.Exp.risch_unknown_local_iff T hT f q hne h hs htop ρ)

example : type_of% @risch_unknown_local_iff.{u} =
    type_of% @_root_.Risch.Exp.risch_unknown_local_iff.{u} := rfl

end Risch.Test.Adr6Statements
