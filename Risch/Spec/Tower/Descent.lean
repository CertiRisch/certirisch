import Risch.Spec.Tower.Classes

/-!
# The integrator's transcendental core (S1): route (d) and answer-completeness

E8: v1's procedure specs give the descent lemma (`int_descent`, `li_descent`, `rde_descent_qlog`);
E9: `OkComplete (Comp T)` on regular towers (S28 `comp_okComplete`), ADR 0034's obligation 2,
extended to amendment B's `prde`/`ld` and amendment C's `rdeE`/`dv` (with `rdeE_no_models`,
`dv_no_models`: a true `no` at a ℚ-log coefficient holds in every model); `pld_undecided_unanswerable` (a leaf `combFam` leaves
undecided has no checked answer; amendment B, re-review L1).

ADR 0036 (signed off by the lead 2026-11-16, draft v3), Appendix A, moved into the library at M1;
amendment B (ADR 0036 §13, signed off by the lead 2026-11-16, draft v3), Appendix C.1;
amendment C (ADR 0036 §14, signed off by the lead 2026-11-17), Appendix D.1.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open scoped Differential

universe u

/-! ## E8: route (d), checked (review H2 (d)): v1's procedure specs give the descent lemma

For each implemented class on a regular tower: a solution in the tower's own data `Lvl n`, or none
in ANY model `MO C n` (exactly `LPess`). From v1's signed-off procedure specs with the library
oracle `combFam`; `rde` only for a ℚ-log coefficient (`DrvQ`'s first clause assumes it). -/

section RouteD
open Risch.QLog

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

/-- **Amendment C: at a ℚ-log coefficient a TRUE `no` holds in every model** (route (d):
`rde_descent_qlog`), as E3's `rde` semantic no does. **v2 (review M1): stated from the meaning
(`LOk`)**, which is what `step_exact` (`ImplExact`) and `CompleteProg` give (they quantify over
CORRECT strategies); `int`'s soundness, exactness and completeness at a P11a exp level use it (the
coefficients `i·Db₀` there are ℚ-log). The accepted form is `rdeE_no_models_of_chk`. -/
theorem rdeE_no_models {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
    (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β)
    (hn : LOk.{u} T (.rdeE β γ) (some .no)) :
    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n β * y = emb C n γ := by
  rcases rde_descent_qlog.{u} T hreg β γ hβ with h | h
  · exact absurd h (hn hreg)
  · exact h

/-- **Amendment C: `dv`'s true `no` holds in every model** (coefficient `0`, ℚ-log; v2, M1: from
`LOk`). -/
theorem dv_no_models {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
    (hn : LOk.{u} T (.dv γ) (some .no)) :
    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ v : MO C n, v′ = emb C n γ := by
  have h0 : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm (0 : Lvl n) := by
    have := rdeCoeff_qlog T 0 []
    simpa [rdeCoeff] using this
  rcases rde_descent_qlog.{u} T hreg 0 γ h0 with ⟨v, hv⟩ | h
  · exact absurd ⟨v, by simpa using hv⟩ (hn hreg)
  · intro C _ _ _ ⟨v, hv⟩
    exact h C ⟨v, by simpa using hv⟩

/-- The accepted forms (soundness, over checked strategies): an accepted `no` is true (C3, C4). -/
theorem rdeE_no_models_of_chk {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
    (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β)
    (hn : LChk T (.rdeE β γ) (some .no) = true) :
    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n β * y = emb C n γ :=
  rdeE_no_models T hreg β γ hβ fun h => rdeELib_no T h β γ (by simpa [LChk] using hn)

theorem dv_no_models_of_chk {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
    (hn : LChk T (.dv γ) (some .no) = true) :
    ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ v : MO C n, v′ = emb C n γ :=
  dv_no_models T hreg γ fun h => dvLib_no T h γ (by simpa [LChk] using hn)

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
  | prde g M rhs =>
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    by_cases hg : QLog.IsQLogForm g
    · obtain ⟨a, -, hm⟩ := prdeLib_spec.{u} T hreg g M rhs hg
      exact ⟨some a, fun _ _ => ⟨a, rfl, hm⟩⟩
    · exact ⟨none, fun _ hg' => absurd hg' hg⟩
  | ld α =>
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    by_cases hα : QLog.IsQLogForm α
    · obtain ⟨a, -, hm⟩ := ldLib_spec T hreg α hα
      cases a with
      | yes z => exact ⟨some (.yes z), hm⟩
      | no => exact ⟨some .no, fun _ _ => hm⟩
    · exact ⟨none, fun _ hα' => absurd hα' hα⟩
  | rdeE β γ =>   -- amendment C (C8): excluded middle in the tower's own data
    classical
    by_cases h : ∃ y : Lvl n, T.D y + β * y = γ
    · obtain ⟨y, hy⟩ := h; exact ⟨some (.sol y), hy⟩
    · exact ⟨some .no, fun _ => h⟩
  | dv γ =>       -- amendment C (C8)
    classical
    by_cases h : ∃ v : Lvl n, T.D v = γ
    · obtain ⟨v, hv⟩ := h; exact ⟨some (.sol v), hv⟩
    · exact ⟨some .no, fun _ => h⟩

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

/-! ## Amendment B (re-review L1): undecided leaves have no checked answer -/

section Undecided
open Risch.QLog

/-- **A leaf that `combFam` leaves undecided has NO checked answer** on a regular tower (the
re-review's `Lemma.lean`, L1): a checked `yes` would make `α` ℚ-log (`α = D(m·b) + z′/z`), which
`combFam` decides (`b1At_qlog`); a checked `no` is `combFam`'s own `no`; `undecided` is never
checked. So no checked strategy is decisive on a path through such a leaf, and the value-level
`step_decides` (§13.7, obligation 1) holds vacuously there. -/
theorem pld_undecided_unanswerable {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hc : combFam T (T.D b) α = .undecided) (a : ExpLogDerivAns (Lvl j)) :
    LChk T (.pld (T.D b) α) a = false := by
  let : Differential (Lvl j) := ⟨T.D⟩
  cases a with
  | yes m z =>
    by_contra h
    simp only [LChk, Bool.not_eq_false, decide_eq_true_eq] at h
    obtain ⟨hz, he⟩ := h
    have hq : IsQLogForm α := by
      rw [he]
      have h1 := (IsQLogForm.deriv (k := Lvl j) b).qsmul (m : ℚ)
      have h2 := IsQLogForm.logDeriv (k := Lvl j) (1 : ℚ) hz
      simp only [Rat.cast_intCast, Rat.cast_one, one_mul] at h1 h2
      exact h1.add h2
    exact (combFam_decides _ _ _).2 (Or.inr (b1At_qlog _ hreg b α hq)) hc
  | no => simp [LChk, hc]
  | undecided => rfl

/-- **`ld`'s `no` is checked only where the library answers `no`** (the re-review's `Lemma.lean`,
second part): with no library answer, `no` is rejected. -/
theorem ld_no_rejected_of_lib_none {n : ℕ} (T : Tower n) (α : Lvl n) (h : ldLib T α = none) :
    LChk T (.ld α) (some .no) = false := by simp [LChk, h]

end Undecided

end Risch.S1
