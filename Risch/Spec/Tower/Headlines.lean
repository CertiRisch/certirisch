import Risch.Spec.Tower.P11bRefines
import Risch.Structure.Statements

/-!
# The integrator's transcendental core (S1): the headlines (E6, S23–S26)

ADR 0036's statements about the specification program, proved at M4: S24 `specAnswer_sound`
(every `LevelImpl`), S26 `specAnswer_ne_unknown`, S25 `specAnswer_unknown_iff` (from S26), S23
`risch_verdict_eq_spec`. S24 is Appendix A's statement (signed off by the lead 2026-11-16, draft
v3), verbatim. S23, S25 and S26 are stated for the concrete `p11bLevel` (ADR 0036 §14.12, the second
amendment found during M4, signed off by the lead 2026-11-17).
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

/-! ## S26, S23, S25 for `p11bLevel` (the second amendment found during M4, ADR 0036 §14.12)

Stated for the concrete implementation: `P11bLevel`'s fields do not compose decisiveness through a
lower `.no` (S0's `lift` reads it as no answer), so the generic forms are not provable from them
(a known limitation, ADR 0034 §6.4). -/

section ForP11b

/-- **Membership in a flattened path** (the converse of S0's `path_flatten`): every question asked
by `flatten impl p` is asked inside the implementation of a question on `p`'s lifted path (`inl`),
or is that question itself, passed through (`inr`; its output open or an unchecked answer). -/
theorem mem_path_flatten {P₀ P₁ : Problems} {R : Type} (impl : Impl P₀ P₁)
    (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) (x : (Problems.plus P₀ P₁).Q)
    (hx : x ∈ (flatten impl p).path σ) :
    ∃ q ∈ p.path (lift impl σ), (∃ y, x = .inl y ∧ y ∈ (impl q).path σ.left) ∨
      (x = .inr q ∧ ((impl q).eval σ.left = .open_ ∨
        ∃ a, (impl q).eval σ.left = .ans a ∧ P₁.chk q a = false)) := by
  induction p generalizing x with
  | ret r => cases hx
  | ask q₀ k ih =>
    have hk : ∀ v, lift impl σ q₀ = v → ∀ x ∈ (flatten impl (k v)).path σ,
        ∃ q ∈ (Prog.ask q₀ k).path (lift impl σ), (∃ y, x = .inl y ∧ y ∈ (impl q).path σ.left) ∨
          (x = .inr q ∧ ((impl q).eval σ.left = .open_ ∨
            ∃ a, (impl q).eval σ.left = .ans a ∧ P₁.chk q a = false)) := by
      intro v hv x hx
      obtain ⟨q, hq, h⟩ := ih v x hx
      refine ⟨q, ?_, h⟩
      simp only [Prog.path, hv]
      exact List.mem_cons_of_mem _ hq
    have h0 : q₀ ∈ (Prog.ask q₀ k).path (lift impl σ) := List.mem_cons_self ..
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨q₀, h0, .inl ⟨y, rfl, hy⟩⟩
    · have hl := lift_eq impl σ q₀
      cases ho : (impl q₀).eval σ.left with
      | ans a =>
        rw [ho] at hx hl
        by_cases hc : P₁.chk q₀ a = true
        · simp only [cont, hc, ↓reduceIte] at hx
          exact hk (some a) (by rw [hl]; simp [liftOut, hc]) x hx
        · simp only [cont, hc, Bool.false_eq_true, ↓reduceIte, Prog.path] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨q₀, h0, .inr ⟨rfl, .inr ⟨a, ho, by simpa using hc⟩⟩⟩
          · exact hk _ (by rw [hl]; simp [liftOut, hc]) x hx
      | no =>
        rw [ho] at hx hl
        exact hk none (by rw [hl]; rfl) x hx
      | open_ =>
        rw [ho] at hx hl
        simp only [cont, Prog.path] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨q₀, h0, .inr ⟨rfl, .inl ho⟩⟩
        · exact hk _ (by rw [hl]; rfl) x hx

/-- `combFam`'s `yes` always solves (both families check it: `expLogDerivX_yes`, and B1's `yes` is
`α = 0`'s `(0, 1)` or a checked root). -/
theorem b1At_yes {j : ℕ} (T : Tower j) (η α z : Lvl j) (m : ℤ) (h : b1At j T η α = .yes m z) :
    z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z := by
  rw [b1At_eq] at h
  by_cases hα : α = 0
  · simp only [hα, ↓reduceIte] at h
    cases h
    refine ⟨one_ne_zero, ?_⟩
    rw [hα, T.D.map_one_eq_zero]; simp
  · simp only [hα, ↓reduceIte] at h
    unfold b1Core at h
    simp only [hα, ↓reduceIte] at h
    repeat' (first | split_ifs at h | split at h)
    all_goals (cases h; try assumption)

theorem combFam_yes {j : ℕ} (T : Tower j) (η α z : Lvl j) (m : ℤ) (h : combFam T η α = .yes m z) :
    z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z := by
  unfold combFam at h
  cases he : expFam T η α with
  | yes m' z' => rw [he] at h; cases h; exact expLogDerivX_yes T η α z m he
  | no => rw [he] at h; cases h
  | undecided => rw [he] at h; exact b1At_yes T η α z m h

/-- A ℚ-log leaf at a regular level has a checked library answer. -/
theorem stratOf_pld_ne_none {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (η α : Lvl n)
    (hq : QLogQ T (.pld η α)) : stratOf (levelOracle.{u} T) (LQ.pld η α) ≠ none := by
  obtain ⟨b, rfl, hα⟩ := hq
  have hd : combFam T (T.D b) α ≠ .undecided :=
    (combFam_decides T (T.D b) α).2 (Or.inr (Risch.QLog.b1At_qlog T hreg b α hα))
  simp only [stratOf, levelOracle]
  cases hc : combFam T (T.D b) α with
  | yes m z =>
    have := combFam_yes T (T.D b) α z m hc
    have hchk : (levelClass.{u} T).chk (LQ.pld (T.D b) α) (.yes m z) = true := by
      simpa [levelClass, LChk] using this
    simp [hchk]
  | no =>
    have hchk : (levelClass.{u} T).chk (LQ.pld (T.D b) α) .no = true := by
      simp [levelClass, LChk, hc]
    simp [hchk]
  | undecided => exact absurd hc hd

/-- On a regular tower the library passes no `QLogQ` implemented question through. -/
theorem libOut_ne_open {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : LQ n)
    (hq : QLogQ T q) (hp : ∀ η α, q ≠ LQ.pld η α) : libOut T q ≠ .open_ := by
  cases q with
  | int a =>
    have hu := runUW_ne_undecided T hreg a
    have ht := runUW_total combFam combFam_correct T hreg a
    simp only [libOut]
    cases hr : runUW combFam T a with
    | int v logs roots => simp [intOut]
    | no => simp [intOut]
    | undecided qs => exact absurd hr (hu qs)
    | internalError => exact absurd hr ht.1
    | notYetImplemented => exact absurd hr ht.2
  | li α η =>
    obtain ⟨r, qs, hr, hrf⟩ := drvs_li_total combFam combFam_correct T hreg α η
    have hqs := drvs_li_nil T hreg α η r qs hr
    subst hqs
    simp only [libOut, hr]
    cases r with
    | sol b c => simp [liOut]
    | no => simp [liOut]
    | fail => exact absurd rfl hrf
  | rde c hs g' =>
    simp only [libOut]
    rcases rdeFromParam_qlog T hreg (rdeCoeff T c hs) g' (rdeCoeff_qlog T c hs) with ⟨y, h⟩ | h <;>
      rw [h] <;> simp [rdeOut]
  | pld η α => exact absurd rfl (hp η α)
  | prde g M rhs =>
    obtain ⟨a, ha, -⟩ := prdeLib_spec.{0} T hreg g M rhs hq
    simp [libOut, ha]
  | ld α =>
    obtain ⟨a, ha, -⟩ := ldLib_spec T hreg α hq
    simp [libOut, ha]
  | rdeE β γ =>
    simp only [libOut, rdeELeaf]
    have := rdeELib_ne_none T hq.1 hreg β γ hq.2
    split
    · exact fun h => by cases h
    · exact absurd ‹_› this
  | dv γ => exact dvLeaf_ne_open T hq hreg γ

theorem left_stratOf_oracleBelow {n : ℕ} (T : Tower n) (s : Step n) :
    Strategy.left (P₀ := CompBelow.{u} T) (P₁ := levelClass.{u} T)
      (stratOf (oracleBelow.{u} (T.snoc s))) = stratOf (oracleBelow.{u} T) := by
  funext x
  simp only [Strategy.left, stratOf, oracleBelow]
  split <;> simp only []

/-- **Under the library oracle the composed implementation asks only answered questions**, for
every `QLogQ` question on a regular tower: the leaves are ℚ-log (`step_qlog`) and decided
(`b1At_qlog`), the implemented questions are never passed through (`libOut_ne_open`,
`libOut_checked`, `implComp_lib`). -/
theorem implComp_lib_answered : ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ q : LQ n,
    QLogQ T q → ∀ x ∈ (implComp p11bImpl.{u} T q).path (stratOf (oracleBelow.{u} T)),
      stratOf (oracleBelow.{u} T) x ≠ none
  | 0, .base, _, q, _, x, hx => by
    change x ∈ (baseImpl.{u} q).path _ at hx
    cases hx
  | _, .snoc T s, hreg, q, hq, x, hx => by
    have hreg' : IsRegularTower T := hreg.of_snoc
    change x ∈ (flatten (implComp p11bImpl.{u} T) (stepImpl.{u} T s q)).path _ at hx
    obtain ⟨q', hq', h⟩ := mem_path_flatten _ _ _ x hx
    have hql : QLogQ T q' := stepImpl_qlogq T _ s hreg q hq q' hq'
    have hl := left_stratOf_oracleBelow.{u} T s
    rcases h with ⟨y, rfl, hy⟩ | ⟨rfl, ho⟩
    · have hy' : y ∈ (implComp p11bImpl.{u} T q').path (stratOf (oracleBelow.{u} T)) := hl ▸ hy
      have := implComp_lib_answered T hreg' q' hql y hy'
      have e : stratOf (oracleBelow.{u} (T.snoc s)) (.inl y) = stratOf (oracleBelow.{u} T) y := by
        rw [← hl]; rfl
      rw [e]; exact this
    · have ho' : (implComp p11bImpl.{u} T q').eval (stratOf (oracleBelow.{u} T)) = .open_ ∨
          ∃ a, (implComp p11bImpl.{u} T q').eval (stratOf (oracleBelow.{u} T)) = .ans a ∧
            (levelClass.{u} T).chk q' a = false := hl ▸ ho
      rw [implComp_lib T hreg' q'] at ho'
      clear ho
      have e : stratOf (P := CompBelow.{u} (T.snoc s)) (oracleBelow.{u} (T.snoc s)) (.inr q') =
          stratOf (levelOracle.{u} T) q' :=
        stratOf_plus_inr (oracleBelow.{u} T) (levelOracle.{u} T) q'
      rw [e]
      rcases ho' with ho | ⟨a, ha, hc⟩
      · by_cases hp : ∀ η α, q' ≠ LQ.pld η α
        · exact absurd ho (libOut_ne_open T hreg' q' hql hp)
        · simp only [not_forall, not_not] at hp
          obtain ⟨η, α, rfl⟩ := hp
          exact stratOf_pld_ne_none T hreg' η α hql
      · have := libOut_checked T hreg' q' a ha
        simp [levelClass, this] at hc

theorem libOracle_left {n : ℕ} (T : Tower n) :
    Strategy.left (P₀ := CompBelow.{u} T) (P₁ := levelClass.{u} T) (stratOf (libOracle.{u} T)) =
      stratOf (oracleBelow.{u} T) := by
  funext x
  simp only [Strategy.left, stratOf, libOracle]
  split <;> simp only []

theorem stratOf_libOracle_inr {n : ℕ} (T : Tower n) (q : LQ n) :
    stratOf (P := Comp.{u} T) (libOracle.{u} T) (.inr q) = stratOf (levelOracle.{u} T) q :=
  stratOf_plus_inr (oracleBelow.{u} T) (levelOracle.{u} T) q

/-- **The specification under the library oracle cites nothing** (`p11bLevel`; S26's core). -/
theorem cited_spec_nil {n : ℕ} (T : Tower n) (f : Lvl n) :
    cited (libOracle.{u} T) (spec p11bLevel.{u}.toLevelImpl T f) = [] := by
  cases hc : checkTower T with
  | relation w =>
    have hs : spec p11bLevel.{u}.toLevelImpl T f = .ret (.invalid w) := by unfold spec; rw [hc]
    rw [hs]; rfl
  | failed => exact absurd hc (checkTower_ne_failed T)
  | regular =>
    have hreg : IsRegularTower T := (checkTower_regular_iff T).mp hc
    rw [spec_eq_flatten _ T f (fun w h => by rw [hc] at h; cases h)]
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    obtain ⟨hx, hn⟩ := mem_cited.mp hx
    obtain ⟨q, hq, h⟩ := mem_path_flatten _ _ _ x hx
    have hq' : q = LQ.int f := by
      simp only [intProg, Prog.path] at hq
      rcases List.mem_cons.mp hq with h | h
      · exact h
      · split at h <;> simp [Prog.path] at h
    subst hq'
    have hl := libOracle_left.{u} T
    rcases h with ⟨y, rfl, hy⟩ | ⟨rfl, ho⟩
    · have hy' : y ∈ (implComp p11bImpl.{u} T (LQ.int f)).path (stratOf (oracleBelow.{u} T)) :=
        hl ▸ hy
      exact implComp_lib_answered T hreg (LQ.int f) trivial y hy' ((congrFun hl y).symm.trans hn)
    · have ho' : (implComp p11bImpl.{u} T (LQ.int f)).eval (stratOf (oracleBelow.{u} T)) = .open_ ∨
          ∃ a, (implComp p11bImpl.{u} T (LQ.int f)).eval (stratOf (oracleBelow.{u} T)) = .ans a ∧
            (levelClass.{u} T).chk (LQ.int f) a = false := hl ▸ ho
      rw [implComp_lib T hreg (LQ.int f)] at ho'
      rcases ho' with ho' | ⟨a, ha, hch⟩
      · exact libOut_ne_open T hreg (LQ.int f) trivial (fun _ _ h => by cases h) ho'
      · have := libOut_checked T hreg (LQ.int f) a ha
        simp [levelClass, this] at hch

/-- **S26 (never `unknown`), for the concrete implementation `p11bLevel`** (restated at M4 from
`∀ L : P11bLevel`, §14.12; the lead's sign-off 2026-11-17). -/
theorem specAnswer_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) :
    ∀ qs, specAnswer p11bLevel.{u}.toLevelImpl T f ≠ .unknown qs := by
  intro qs h
  unfold specAnswer report at h
  rw [cited_spec_nil] at h
  split at h <;> simp at h

/-- **S25 (`integrate_unknown_iff` for S1), for `p11bLevel`** (restated at M4; proved from S26). -/
theorem specAnswer_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    {qs : List (Comp.{u} T).Q} (h : specAnswer p11bLevel.{u}.toLevelImpl T f = .unknown qs)
    {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec p11bLevel.{u}.toLevelImpl T f) →
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q) ∧
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c) :=
  absurd h (specAnswer_ne_unknown T f qs)

/-- **S23 (`risch` refines the specification on verdicts), for `p11bLevel`** (restated at M4;
route (i): `refines` at `int f` through `implComp_lib`, S26's `cited_spec_nil`, `risch_eq_rischB`). -/
theorem risch_verdict_eq_spec {n : ℕ} (T : Tower n) (f : Lvl n) :
    verdictR (risch T f) = verdictA (specAnswer p11bLevel.{u}.toLevelImpl T f) := by
  have hsa : specAnswer p11bLevel.{u}.toLevelImpl T f =
      report (libOracle.{u} T) (spec p11bLevel.{u}.toLevelImpl T f) := rfl
  cases hc : checkTower T with
  | relation w =>
    have hs : spec p11bLevel.{u}.toLevelImpl T f = .ret (.invalid w) := by unfold spec; rw [hc]
    have hr : risch T f = .invalidTower w := by
      show rischW T f = _; unfold rischW; rw [hc]
    rw [hr, hsa, hs]; rfl
  | failed => exact absurd hc (checkTower_ne_failed T)
  | regular =>
    have hreg : IsRegularTower T := (checkTower_regular_iff T).mp hc
    have hl := libOracle_left.{u} T
    have hev : (implComp p11bImpl.{u} T (LQ.int f)).eval
        (Strategy.left (P₀ := CompBelow.{u} T) (P₁ := levelClass.{u} T)
          (stratOf (libOracle.{u} T))) = libOut T (LQ.int f) := by
      rw [hl]; exact implComp_lib T hreg (LQ.int f)
    have hsp : (spec p11bLevel.{u}.toLevelImpl T f).eval (stratOf (libOracle.{u} T)) =
        (intProg.{u} T f).eval (lift (implComp p11bImpl.{u} T) (stratOf (libOracle.{u} T))) := by
      rw [spec_eq_flatten _ T f (fun w h => by rw [hc] at h; cases h)]
      exact eval_flatten _ _ _
    have hlift := (lift_eq (implComp p11bImpl.{u} T) (stratOf (libOracle.{u} T)) (LQ.int f)).trans
      (congrArg (liftOut (P₁ := levelClass.{u} T) (LQ.int f) (stratOf (libOracle.{u} T))) hev)
    rw [risch_eq_rischB T hreg f, hsa]
    unfold report
    rw [cited_spec_nil, hsp]
    simp only [intProg, Prog.eval, hlift]
    have hu := runUW_ne_undecided T hreg f
    have ht := runUW_total combFam combFam_correct T hreg f
    cases hr : runUW combFam T f with
    | int v logs roots =>
      have hck := runUW_int_check combFam T f v logs roots hr
      have hlc : LChk T (LQ.int f) (some ⟨v, logs, roots⟩) = true :=
        libOut_checked T hreg (LQ.int f) _ (by simp [libOut, hr, intOut])
      simp only [rischB, hr, libOut, intOut, liftOut, levelClass, hlc, ↓reduceIte]
      simp only [hck, ↓reduceDIte]; rfl
    | no => simp [rischB, hr, libOut, intOut, liftOut, verdictR, verdictA, Prog.eval]
    | undecided qs => exact absurd hr (hu qs)
    | internalError => exact absurd hr ht.1
    | notYetImplemented => exact absurd hr ht.2

end ForP11b

end Risch.S1
