import Risch.Spec.Tower.Classes
import Risch.QLog.Headline
import Risch.QLog.Drv
import Risch.P11b.Spec.RunWAll
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.DrvsTotal
import Risch.P11b.Spec.DrvsQs
import Risch.P11b.Spec.RdeFromParam
import Risch.Run.CitedUndecided

/-!
# The integrator's transcendental core (S1): route (d) and answer-completeness

E8: v1's procedure specs give the descent lemma (`int_descent`, `li_descent`, `rde_descent_qlog`);
E9: `OkComplete (Comp T)` on regular towers (S28 `comp_okComplete`), ADR 0034's obligation 2.

ADR 0036 (signed off by the lead 2026-11-16, draft v3), Appendix A, moved into the library at M1.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

universe u

/-! ## E8: route (d), checked (review H2 (d)): v1's procedure specs give the descent lemma

For each implemented class on a regular tower: a solution in the tower's own data `Lvl n`, or none
in ANY model `MO C n` (exactly `LPess`). From v1's signed-off procedure specs with the library
oracle `combFam`; `rde` only for a ℚ-log coefficient (`DrvQ`'s first clause assumes it). -/

section RouteD
open Risch.QLog

/-- The key step: on a regular tower, `combFam` leaves no ℚ-log question undecided, so a cited
ℚ-log question is impossible (K1-B3 `b1At_qlog` + `combFam_decides`). -/
theorem not_cited_of_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : PLDQ T)
    (hq : q.QLog) : ¬ CitedBy combFam q := by
  intro hc
  have hreg' := isRegularTower_prefix T hreg q.j (by have := q.hj; omega)
  have hb := b1At_qlog _ hreg' q.b q.α hq
  exact (combFam_decides _ _ _).2 (Or.inr hb) hc

/-- **`int`: descent from v1.** -/
theorem int_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (a : Lvl n) :
    (∃ c : TowerIntegralCert T a, checkTowerIntegral T a c = true) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a) := by
  cases h : runUW combFam T a with
  | int v logs roots => exact .inl ⟨_, runUW_int_check combFam T a v logs roots h⟩
  | no => exact .inr fun C _ _ _ => runUW_no C combFam combFam_correct T hreg a h
  | undecided qs =>
    exfalso
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
      (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct T hreg a qs h).1
    exact not_cited_of_qlog T hreg q (runUW_qlog_all combFam T hreg a qs h q hq)
      (runUW_cited combFam T a qs h q hq)
  | internalError => exact absurd h (runUW_total combFam combFam_correct T hreg a).1
  | notYetImplemented => exact absurd h (runUW_total combFam combFam_correct T hreg a).2

/-- **`li`: descent from v1** (its questions are ℚ-log unconditionally, `drvs_qlog`). -/
theorem li_descent {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α η : Lvl n) :
    (∃ b c : Lvl n, T.D c = 0 ∧ α = T.D b + c * η) ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η := by
  obtain ⟨r, qs, hli, hr⟩ := drvs_li_total combFam combFam_correct T hreg α η
  have hnil : ∀ q ∈ qs, False := fun q hq =>
    not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).2.1 α η r qs hli q hq)
      ((drvs_allCited combFam T).2.1 α η r qs hli q hq)
  cases r with
  | sol b c =>
    left
    have := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg α η
    rw [hli] at this
    exact ⟨b, c, this⟩
  | no =>
    right
    intro C _ _ _
    have := drvs_li_spec C combFam combFam_correct T hreg α η
    rw [hli] at this
    exact this (fun q hq => (hnil q hq).elim)
  | fail => exact absurd rfl hr

/-- **`rde`: descent from v1 only for a ℚ-log coefficient** (`DrvQ`'s first clause assumes it). -/
theorem rde_descent_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (g g' : Lvl n)
    (hg : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    (∃ y : Lvl n, T.D y + g * y = g') ∨
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g' := by
  have hspec := fun (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] =>
    rdeFromParam_spec T hreg C (drvs combFam T).param
      (drvs_spec C combFam combFam_correct T hreg).1 g g'
  cases h : rdeFromParam (drvs combFam T).param g g' with
  | sol y =>
    have := rdeFromParam_spec T hreg (AlgebraicClosure ℚ) (drvs combFam T).param
      (drvs_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg).1 g g'
    rw [h] at this; exact .inl ⟨y, this⟩
  | no => exact .inr fun C _ _ _ => by have := hspec C; rw [h] at this; exact this
  | undecided qs =>
    exfalso
    obtain ⟨hne, a, ha⟩ := rdeFromParam_qs _ g g' qs h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    exact not_cited_of_qlog T hreg q ((drvs_qlog combFam T hreg).1 g 1 ![g'] a qs hg ha q hq)
      ((drvs_allCited combFam T).1 g 1 ![g'] a qs ha q hq)
  | err =>
    exact absurd h (rdeFromParam_ne_err _ g g'
      (drvs_param_ne_none combFam combFam_correct T hreg g ![g']))

end RouteD

/-! ## E9: `OkComplete (Comp T)` on regular towers (v3; re-review M1) -/

/-- **Every level question has a true answer on a regular tower**, from route (d) (E8) and the
semantic no (E3): ADR 0034's S8 and S14 then apply as signed off, with no amendment. -/
theorem levelClass_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (levelClass.{u} T) := by
  intro q
  cases q with
  | li α η =>
    rcases li_descent.{u} T hreg α η with ⟨b, c, hc, he⟩ | h
    · exact ⟨some (b, c), hc, he⟩
    · exact ⟨none, h⟩
  | rde c hs g' =>
    rcases rde_descent_qlog.{u} T hreg (rdeCoeff T c hs) g' (rdeCoeff_qlog T c hs) with
      ⟨y, hy⟩ | h
    · exact ⟨some y, hy⟩
    · exact ⟨none, h⟩
  | int a =>
    rcases int_descent.{u} T hreg a with ⟨c, hc⟩ | h
    · exact ⟨some c, hc⟩
    · exact ⟨none, h⟩
  | pld η α => exact pld_okComplete T η α

theorem okComplete_plus {P₀ P₁ : Problems} (h₀ : OkComplete P₀) (h₁ : OkComplete P₁) :
    OkComplete (Problems.plus P₀ P₁) := by
  intro q
  cases q with
  | inl q => exact h₀ q
  | inr q => exact h₁ q

theorem compBelow_okComplete : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    OkComplete (CompBelow.{u} T)
  | 0, .base, _ => fun e => e.elim
  | _, .snoc T _, hreg =>
    okComplete_plus (compBelow_okComplete T hreg.of_snoc) (levelClass_okComplete T hreg.of_snoc)

/-- **S28 (`OkComplete (Comp T)` on regular towers; ADR 0034 §4.1 obligation 2, met as signed
off).** -/
theorem comp_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (Comp.{u} T) :=
  okComplete_plus (compBelow_okComplete T hreg) (levelClass_okComplete T hreg)

end Risch.S1
