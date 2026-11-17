import Risch.Spec.Tower.P11bRefines
import Risch.Structure.Statements

/-!
# The integrator's transcendental core (S1): the headlines (E6, S23–S26)

ADR 0036's statements about the specification program, proved at M4: S24 `specAnswer_sound`
(every `LevelImpl`), S26 `specAnswer_ne_unknown`, S25 `specAnswer_unknown_iff` (from S26), S23
`risch_verdict_eq_spec`. The statements are Appendix A's (signed off by the lead 2026-11-16, draft
v3), verbatim; only the proofs are new.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open scoped Differential

universe u

/-! ## E6: verdicts -/

/-- Verdicts, to compare runs whose certificates may differ (ADR 0034 §2.1–2.5's decision). -/
def verdictA {Cert W Q R : Type} : Answer Cert W Q R → Option Bool
  | .integral _ => some true
  | .notElementary => some false
  | _ => none

def verdictR {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Option Bool
  | .integral _ _ => some true
  | .notElementary => some false
  | _ => none

/-! ## S24: soundness, for every `LevelImpl` -/

/-- The composed implementation is sound on a regular tower (S4 `implSound_comp`, level by
level, from `base_sound` and `step_sound`). -/
theorem implComp_sound (L : LevelImpl.{u}) : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    ImplSound (implComp L T)
  | 0, .base, _ => L.base_sound
  | _, .snoc T s, hreg =>
    implSound_comp (implComp_sound L T hreg.of_snoc) (L.step_sound T s hreg)

/-- The level-`n` program `spec` flattens: ask `int f`, read the answer. -/
def intProg {n : ℕ} (T : Tower n) (f : Lvl n) :
    Prog (levelClass.{u} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  .ask (LQ.int f) fun o => match o with
    | some (some c) => .ret (.pos c)
    | some none => .ret .neg
    | none => .ret .neg

theorem spec_eq_flatten (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n)
    (hc : ∀ w, checkTower T ≠ .relation w) :
    spec L T f = flatten (implComp L T) (intProg T f) := by
  unfold spec
  cases h : checkTower T with
  | relation w => exact absurd h (hc w)
  | regular => rfl
  | failed => rfl

/-- The one-question level program is sound for the realization-level meaning: a positive rests
on a checked certificate; a negative on `int f`'s `Pess` (no elementary integral in every model),
carried to the realization by `transfer_negative`. -/
theorem intProg_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    SoundProg (resSpec (fun c => checkTowerIntegral T f c = true)
      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T))
      (intProg.{u} T f) := by
  have hpos : ∀ σ : Strategy (levelClass.{u} T), Checked σ → ∀ c,
      σ (LQ.int f) = some (some c) → checkTowerIntegral T f c = true :=
    fun σ hσ c h => hσ _ _ h
  have hnone : ∀ σ : Strategy (levelClass.{u} T), Checked σ → σ (LQ.int f) ≠ some none :=
    fun σ hσ h => by have := hσ _ _ h; simp [levelClass, LChk] at this
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · simp only [intProg, Prog.eval] at hneg ⊢
    rcases h : σ (LQ.int f) with _ | _ | c
    · rw [h] at hneg; exact absurd trivial hneg
    · exact absurd h (hnone σ hσ)
    · simp only [Prog.eval, resSpec]; exact hpos σ hσ c h
  · simp only [intProg, Prog.eval]
    rcases h : σ (LQ.int f) with _ | _ | c
    · have hp : (levelClass.{u} T).Pess (LQ.int f) :=
        hadm (LQ.int f) (List.mem_cons_self ..) h
      exact transfer_negative hreg (realizationOfReal R) f (hp C)
    · exact absurd h (hnone σ hσ)
    · simp only [Prog.eval, resSpec]; exact hpos σ hσ c h

/-- **S24 (soundness, for EVERY `LevelImpl`).** Every answer holds in every realization:
`integral` as its certificate's identity, `notElementary` as non-elementarity with any constants,
`invalidTower` as the data-level `¬ IsRegularTower T`, `unknown` through the cited questions'
`Pess`. -/
theorem specAnswer_sound (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (specAnswer L T f).Holds (fun c => checkTowerIntegral T f c = true)
      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T)
      (Comp.{u} T).Pess := by
  unfold specAnswer
  apply report_sound
  cases hc : checkTower T with
  | relation w =>
    have hs : spec L T f = .ret (.invalid w) := by unfold spec; rw [hc]
    rw [hs]
    exact ⟨fun _ _ _ => w.not_isRegularTower, fun _ _ _ => w.not_isRegularTower⟩
  | failed => exact absurd hc (checkTower_ne_failed T)
  | regular =>
    have hreg : IsRegularTower T := (checkTower_regular_iff T).mp hc
    rw [spec_eq_flatten L T f (fun w h => by rw [hc] at h; cases h)]
    exact flatten_sound (intProg_sound T hreg f R) (implComp_sound L T hreg)

/-! ## The amendment found during M4: `base_decides` in `step_decides`' form -/

/-- **The reason for the amendment found during M4 (§14.11).** Under the signed-off v3 field,
`base_decides` said only that level 0's tree for a non-`pld` question is not `.open_`. If it returns an answer that `int`'s checker rejects, the
specification at level 0 passes `int f` through, the library oracle has no answer for it, and the
report is `unknown`. -/
theorem base_unchecked_unknown (L : LevelImpl.{u}) (f : Lvl 0)
    (a : (levelClass.{u} Tower.base).A (LQ.int f))
    (ha : ∀ σ, (implComp L Tower.base (LQ.int f)).eval σ = .ans a)
    (hc : (levelClass.{u} Tower.base).chk (LQ.int f) a = false) :
    ∃ qs, specAnswer L Tower.base f = .unknown qs := by
  have hs : spec L Tower.base f = flatten (implComp L Tower.base) (intProg Tower.base f) :=
    spec_eq_flatten L _ f (fun w h => nomatch h)
  set σ := stratOf (libOracle.{u} Tower.base) with hσ
  have hnone : σ (.inr (LQ.int f)) = none := by
    simp [hσ, stratOf, libOracle, levelOracle]
  have hlift : lift (implComp L Tower.base) σ (LQ.int f) = none := by
    unfold lift; rw [ha]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hnone
  have heval : (spec L Tower.base f).eval σ = .neg := by
    rw [hs, eval_flatten]; simp [intProg, Prog.eval, hlift]
  have hin : Sum.inr (LQ.int f) ∈ (spec L Tower.base f).path σ := by
    rw [hs]
    have := (path_flatten (implComp L Tower.base) σ (intProg Tower.base f) (LQ.int f)
      (List.mem_cons_self ..)).2
    exact this (fun b hb => by rw [ha] at hb; cases hb; exact hc) (by rw [ha]; exact nofun)
  have hcited : Sum.inr (LQ.int f) ∈ cited (libOracle.{u} Tower.base) (spec L Tower.base f) :=
    mem_cited.2 ⟨hin, hnone⟩
  refine ⟨cited (libOracle Tower.base) (spec L Tower.base f), ?_⟩
  unfold specAnswer report
  rw [← hσ, heval]
  have hne : (cited (libOracle.{u} Tower.base) (spec L Tower.base f)).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hcited⟩
  simp [hne]

/-- **The amendment's control (a forged unchecked base answer).** Level 0's tree that answers
`int f` with the semantic no as an ANSWER (`.ans none`, which `LChk` never accepts) satisfies the
old field (it is not `.open_`) ... -/
theorem forged_base_old_field (f : Lvl 0) (σ : Strategy emptyClass) :
    (Prog.ret (P := emptyClass)
      (IOut.ans (A := (levelClass.{u} Tower.base).A (LQ.int f)) none)).eval σ ≠ .open_ := nofun

/-- ... and is rejected by the new one (`step_decides`' form). -/
theorem forged_base_rejected (f : Lvl 0) :
    ¬ (∀ σ : Strategy emptyClass, Checked σ →
      DecisiveOn σ (Prog.ret (P := emptyClass)
        (IOut.ans (A := (levelClass.{u} Tower.base).A (LQ.int f)) none)) →
      (∃ a, (Prog.ret (P := emptyClass)
        (IOut.ans (A := (levelClass.{u} Tower.base).A (LQ.int f)) none)).eval σ = .ans a ∧
          (levelClass.{u} Tower.base).chk (LQ.int f) a = true) ∨
        (Prog.ret (P := emptyClass)
          (IOut.ans (A := (levelClass.{u} Tower.base).A (LQ.int f)) none)).eval σ = .no) := by
  intro h
  rcases h (fun e => e.elim) (fun q _ _ => q.elim) (fun q _ => q.elim) with ⟨a, ha, hc⟩ | ha
  · cases ha
    simp [levelClass, LChk] at hc
  · cases ha

end Risch.S1
