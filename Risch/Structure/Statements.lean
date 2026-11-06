import Risch.Structure.Descent
import Risch.Structure.Span

/-!
# ADR 0006's signed-off statements (S0a–S7, S6b, S6c, H1–H7, C1, C2)

Moved from the signed-off ADR 0006 draft v4 (Appendix A) unchanged, and all proved (no `sorry`;
`Test/Adr6Statements.lean` checks every statement against its signed-off text). H1–H7 are about
`rischV`, the run with the tower check; before the switch its regular branch is `risch`, which is
`risch'`.
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential
open Matrix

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
    (∃ v : Lvl n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQ r T.w := by
  have hDθ : T.D ∘ T.theta = T.w := funext fun i => Tower.D_theta T i
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, q, hrq⟩ := structure_radical T hT 1 one_ne_zero v u (by rw [Int.cast_one, one_mul, hv])
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrq
    rw [Derivation.map_add, D_combQ, show T.D ((q : ℚ) : Lvl n) = 0 from by
      let _ : Differential (Lvl n) := ⟨T.D⟩; exact Run.deriv_ratCast _] at hD
    rw [combQ_neg, ← hv, ← show (fun i => T.D (T.theta i)) = T.w from hDθ]
    linear_combination hD
  · rintro ⟨r, hr⟩
    refine ⟨combQ r T.theta, ?_⟩
    rw [D_combQ, show (fun i => T.D (T.theta i)) = T.w from hDθ, hr]

/-- **S3 (Cor. 9.3.1 (ii), p.284, on towers).** On a regular tower, `b′` is the logarithmic
derivative of a radical iff it is a ℚ-combination of the `wᵢ`. -/
theorem deriv_isLogDerivRadical_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (b : Lvl n) :
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQ r T.w := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hDθ : (fun i => T.D (T.theta i)) = T.w := funext fun i => Tower.D_theta T i
  constructor
  · rintro ⟨m, v, hm, hv, hmv⟩
    obtain ⟨r, q, hrq⟩ := structure_radical T hT m hm b v hmv
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrq
    rw [Derivation.map_add, D_combQ, hDθ,
      show T.D ((q : ℚ) : Lvl n) = 0 from Run.deriv_ratCast _] at hD
    rw [combQ_neg]
    linear_combination hD
  · rintro ⟨r, hr⟩
    set N := denL r with hN
    have hρ : ∀ i, T.rad i ≠ 0 := fun i => (Tower.rad_spec T i).1
    obtain ⟨hz, hlog⟩ := logDeriv_radProd T (fun j => ((N : ℚ) * r j).num) T.rad hρ
    refine ⟨N, radProd (fun j => ((N : ℚ) * r j).num) T.rad,
      by exact_mod_cast (denL_pos r).ne', hz, ?_⟩
    show (((N : ℤ)) : Lvl n) * T.D b = T.D _ / _
    rw [hlog, hr, Int.cast_natCast]
    unfold combQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : T.D (T.rad j) / T.rad j = T.w j := by
      rw [(Tower.rad_spec T j).2, mul_div_cancel_right₀ _ (hρ j)]
    rw [hw, show (((((N : ℚ) * r j).num : ℤ)) : Lvl n) = (((N : ℚ) * r j : ℚ) : Lvl n) from by
      rw [← Rat.cast_intCast, denL_mul_num]]
    push_cast
    ring

/-- **S4.** The rows of `flatQ` are exactly the ℚ-relations of the family. -/
theorem flatQ_spec (k : ℕ) {m : ℕ} (v : Fin m → Lvl k) (r : Fin m → ℚ) :
    combQ r v = 0 ↔ ∀ row ∈ flatQ k v, ∑ j, r j * row j = 0 := by
  induction k with
  | zero =>
    have e : combQ r v = ∑ j, Frac.C (r j) * ofL0 (v j) := by
      unfold combQ
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq_ratCast Frac.C]
      rfl
    rw [e]
    exact coeffRows_comb_eq_zero_iff (fun j => ofL0 (v j)) r
  | succ k ih =>
    have e : combQ r v = ∑ j, Frac.C ((r j : Lvl k)) * ofL (v j) := by
      unfold combQ
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_ratCast]
      rfl
    rw [e]
    refine (coeffRows_comb_eq_zero_iff (fun j => ofL (v j)) (fun j => (r j : Lvl k))).trans ?_
    show _ ↔ ∀ row' ∈ ((coeffRows fun j => (ofL (v j)).1).2).flatMap (flatQ k), _
    simp only [List.mem_flatMap]
    constructor
    · rintro H row' ⟨row, hrow, hrow'⟩
      exact (ih row).mp (H row hrow) row' hrow'
    · intro H row hrow
      exact (ih row).mpr fun row' hrow' => H row' ⟨row, hrow, hrow'⟩

/-- **S5.** `spanQ` is exact, on every level. -/
theorem spanQ_spec {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) :
    (∀ r, spanQ g f = some r → combQ r g = f) ∧
    (spanQ g f = none → ∀ r : Fin m → ℚ, combQ r g ≠ f) := by
  set rows := flatQ k (Fin.snoc g f : Fin (m + 1) → Lvl k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQ g f = match Linear.solveArr rows.length m A b with
      | .inl x => some (Linear.Arr.toVec m x)
      | .inr _ => none := rfl
  have hM : Linear.Arr.toMatrix rows.length m A = fun i j => (rows.get i) j.castSucc := by
    funext i j
    simp [Linear.Arr.toMatrix, hA, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have hbv : Linear.Arr.toVec rows.length b = fun i => (rows.get i) (Fin.last m) := by
    funext i
    simp [Linear.Arr.toVec, hb, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  -- `combQ r g = f` iff `r` solves the system
  have key : ∀ r : Fin m → ℚ, combQ r g = f ↔
      Linear.Arr.toMatrix rows.length m A *ᵥ r = Linear.Arr.toVec rows.length b := by
    intro r
    have h4 := flatQ_spec k (Fin.snoc g f : Fin (m + 1) → Lvl k) (Fin.snoc r (-1))
    rw [combQ_snoc, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
    rw [h4, hM, hbv]
    constructor
    · intro H
      funext i
      have := H (rows.get i) (List.get_mem _ _)
      rw [Fin.sum_univ_castSucc] at this
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at this
      simp only [Matrix.mulVec, dotProduct]
      rw [show (∑ x, rows.get i x.castSucc * r x) = ∑ x, r x * rows.get i x.castSucc from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      linear_combination this
    · intro H row hrow
      rw [← hrows] at hrow
      obtain ⟨i, rfl⟩ := List.get_of_mem hrow
      have := congrFun H i
      simp only [Matrix.mulVec, dotProduct] at this
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [show (∑ x, rows.get i x.castSucc * r x) = ∑ x, r x * rows.get i x.castSucc from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _] at this
      linear_combination this
  have hsol := Linear.solveArr_eq rows.length m A b
  have hsp := Linear.solve_spec rows.length m (Linear.Arr.toMatrix rows.length m A)
    (Linear.Arr.toVec rows.length b)
  constructor
  · intro r hr
    rw [hspan] at hr
    cases hs : Linear.solveArr rows.length m A b with
    | inl x =>
      rw [hs] at hr hsol
      simp only [Option.some.injEq] at hr
      subst hr
      rw [Sum.map_inl] at hsol
      rw [← hsol] at hsp
      exact (key _).mpr hsp
    | inr y => rw [hs] at hr; exact absurd hr (by simp)
  · intro hn r hr
    rw [hspan] at hn
    cases hs : Linear.solveArr rows.length m A b with
    | inl x => rw [hs] at hn; exact absurd hn (by simp)
    | inr y =>
      rw [hs, Sum.map_inr] at hsol
      rw [← hsol] at hsp
      obtain ⟨hyA, hyb⟩ := hsp
      apply hyb
      rw [← (key r).mp hr, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]

/-- A new constant refutes regularity. -/
theorem TowerRelation.not_isRegularTower {n : ℕ} {T : Tower n} (w : TowerRelation T) :
    ¬ IsRegularTower T := fun hT => by
  obtain ⟨q, hq⟩ := hT w.a w.deriv_eq
  exact w.not_rat q hq

/-- The exp step's radical: `z = ∏ ρⱼ^{N·rⱼ}` is nonzero and `z′/z = N·Σ rⱼwⱼ`. -/
theorem radProd_denL_spec {n : ℕ} (T : Tower n) (r : Fin n → ℚ) :
    radProd (fun j => ((denL r : ℚ) * r j).num) T.rad ≠ 0 ∧
      T.D (radProd (fun j => ((denL r : ℚ) * r j).num) T.rad) /
        radProd (fun j => ((denL r : ℚ) * r j).num) T.rad = (denL r : Lvl n) * combQ r T.w := by
  have hρ : ∀ i, T.rad i ≠ 0 := fun i => (Tower.rad_spec T i).1
  obtain ⟨hz, hlog⟩ := logDeriv_radProd T (fun j => ((denL r : ℚ) * r j).num) T.rad hρ
  refine ⟨hz, ?_⟩
  rw [hlog]
  unfold combQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : T.D (T.rad j) / T.rad j = T.w j := by
    rw [(Tower.rad_spec T j).2, mul_div_cancel_right₀ _ (hρ j)]
  rw [hw, show ((((denL r : ℚ) * r j).num : ℤ) : Lvl n) = (((denL r : ℚ) * r j : ℚ) : Lvl n) from by
    rw [← Rat.cast_intCast, denL_mul_num]]
  push_cast
  ring

/-- **S6c (v3).** The step logic accepts exactly correct span witnesses, on **any** tower: it
answers `relation` on `some r` iff `Σ rᵢwᵢ` is the step's target. So a forged `r` gives `failed`
(rule 9b), never `relation`. -/
theorem stepFrom_relation_iff {k : ℕ} (T : Tower k) (s : Step k) (r : Fin k → ℚ) :
    (∃ w, stepFrom T s (some r) = .relation w) ↔ combQ r T.w = stepTarget T s := by
  have hDθ : T.D (combQ r T.theta) = combQ r T.w := by
    rw [D_combQ]
    exact congrArg (combQ r) (funext fun i => Tower.D_theta T i)
  cases s with
  | log u hu =>
    simp only [stepFrom, stepTarget]
    split_ifs with h
    · exact ⟨fun _ => hDθ ▸ h, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => (nomatch hw), fun h2 => absurd (hDθ.trans h2) h⟩
  | exp b =>
    obtain ⟨hz, hlog⟩ := radProd_denL_spec T r
    have hN : (denL r : Lvl k) ≠ 0 := Nat.cast_ne_zero.mpr (denL_pos r).ne'
    simp only [stepFrom, stepTarget]
    split_ifs with h
    · refine ⟨fun _ => ?_, fun _ => ⟨_, rfl⟩⟩
      rw [hlog, Int.cast_natCast] at h
      exact (mul_left_cancel₀ hN h).symm
    · refine ⟨fun ⟨_, hw⟩ => hw.elim, fun h2 => absurd ?_ h⟩
      rw [hlog, Int.cast_natCast, h2]

/-- **S6a.** One step, over a regular tower: `regular` iff the extended tower is regular, and never
`failed`. (Over an irregular tower the answer says nothing; `checkTower` never asks then.) -/
theorem stepCheck_spec {k : ℕ} (T : Tower k) (hT : IsRegularTower T) (s : Step k) :
    (stepCheck T s = .regular ↔ IsRegularTower (T.snoc s)) ∧ stepCheck T s ≠ .failed := by
  have hspan := spanQ_spec T.w (stepTarget T s)
  unfold stepCheck
  cases hq : spanQ T.w (stepTarget T s) with
  | none =>
    have hno := hspan.2 hq
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp [stepFrom]⟩
    cases s with
    | log u hu =>
      refine (IsRegularTower.snoc_log_iff hT hu).mpr fun v hv => ?_
      obtain ⟨r, hr⟩ := (logDeriv_isDeriv_iff T hT u).mp ⟨v, hv⟩
      exact hno r hr.symm
    | exp b =>
      refine (IsRegularTower.snoc_exp_iff hT).mpr fun hrad => ?_
      obtain ⟨r, hr⟩ := (deriv_isLogDerivRadical_iff T hT b).mp hrad
      exact hno r hr.symm
  | some r =>
    obtain ⟨w, hw⟩ := (stepFrom_relation_iff T s r).mpr (hspan.1 r hq)
    rw [hw]
    exact ⟨⟨fun h => (nomatch h), fun h => absurd h w.not_isRegularTower⟩, fun h => nomatch h⟩

/-- **S6.** The check answers `regular` exactly on regular towers. -/
theorem checkTower_regular_iff {n : ℕ} (T : Tower n) :
    checkTower T = .regular ↔ IsRegularTower T := by
  induction T with
  | base => exact ⟨fun _ => IsRegularTower.base, fun _ => rfl⟩
  | snoc T s ih =>
    simp only [checkTower]
    cases hc : checkTower T with
    | regular => exact (stepCheck_spec T (ih.mp hc) s).1
    | relation w =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTower.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩
    | failed =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTower.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩

/-- **S7.** The check never fails. -/
theorem checkTower_ne_failed {n : ℕ} (T : Tower n) : checkTower T ≠ .failed := by
  induction T with
  | base => exact fun h => nomatch h
  | snoc T s ih =>
    simp only [checkTower]
    cases hc : checkTower T with
    | regular => exact (stepCheck_spec T ((checkTower_regular_iff T).mp hc) s).2
    | relation w => exact fun h => nomatch h
    | failed => exact absurd hc ih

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

/-- The run never answers `invalidTower`: no branch of `risch'` produces it (ADR 0006 A3). -/
theorem risch_ne_invalidTower {n : ℕ} (T : Tower n) (f : Lvl n) (w : TowerRelation T) :
    risch T f ≠ .invalidTower w := by
  show risch' T f ≠ _
  unfold risch'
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

/-- **H1 (`risch_sound` without `IsRegularTower`).** Every answer holds in every realization. -/
theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischV T f).Holds ρ := by
  unfold rischV
  split
  · next w _ => exact w.not_isRegularTower
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc => exact risch_sound T ((checkTower_regular_iff T).mp hc) f ρ

/-- **H2.** `invalidTower` exactly on irregular towers. -/
theorem rischV_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischV T f = .invalidTower w) ↔ ¬ IsRegularTower T := by
  unfold rischV
  split
  · next w _ => exact ⟨fun _ => w.not_isRegularTower, fun _ => ⟨w, rfl⟩⟩
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc =>
    have hT := (checkTower_regular_iff T).mp hc
    exact ⟨fun ⟨w, hw⟩ => absurd hw (risch_ne_invalidTower T f w), fun h => absurd hT h⟩

/-- **H3 (`risch_ne_internal` without `IsRegularTower`).** -/
theorem rischV_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischV T f ≠ .unknown .notYetImplemented ∧ rischV T f ≠ .unknown .internalError := by
  unfold rischV
  split
  · exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc => exact risch_ne_internal T ((checkTower_regular_iff T).mp hc) f

/-- **H4 (`risch_ne_unknown_of_logTower` without `IsRegularTower`).** -/
theorem rischV_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n)
    (r : UnknownReason T) : rischV T f ≠ .unknown r := by
  unfold rischV
  split
  · exact fun h => nomatch h
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc => exact risch_ne_unknown_of_logTower T hT ((checkTower_regular_iff T).mp hc) f r

/-- **H5 (`risch_unknown_sound` without `IsRegularTower`).** -/
theorem rischV_unknown_sound {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  unfold rischV at h
  split at h
  · exact nomatch h
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc => exact risch_unknown_sound T ((checkTower_regular_iff T).mp hc) f qs hne h hno ρ

/-- **H6 (`risch_unknown_iff` without `IsRegularTower`).** -/
theorem rischV_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := by
  unfold rischV at h
  split at h
  · exact nomatch h
  · next hc => exact absurd hc (checkTower_ne_failed T)
  · next hc => exact Exp.risch_unknown_iff T ((checkTower_regular_iff T).mp hc) f qs hne h ρ

/-- **H7.** On a regular tower `rischV` is `risch` (so every v1 headline carries over). -/
theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
    rischV T f = risch T f := by
  unfold rischV
  rw [(checkTower_regular_iff T).mpr hT]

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
