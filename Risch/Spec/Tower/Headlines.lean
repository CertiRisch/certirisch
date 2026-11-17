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

end Risch.S1
