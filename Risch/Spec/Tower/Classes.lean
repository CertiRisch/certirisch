import Risch.Spec.Tower.Level
import Risch.Tower.ModelOver
import Risch.B1.Comb
import Risch.Run.S14
import Risch.Run.Question
import Risch.DifferentialAlgebra.Elementary
import Risch.QLog.Headline
import Risch.QLog.Drv
import Risch.P11b.Spec.RunWAll
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.DrvsTotal
import Risch.P11b.Spec.DrvsQs
import Risch.P11b.Spec.RdeFromParam
import Risch.P11b.Spec.LogDeriv3Spec
import Risch.P11b.Spec.LogDeriv3Total
import Risch.Run.CitedUndecided
import Risch.Exp.Spec.RdeX
import Risch.Exp.Spec.RunU
import Risch.QLog.Run

/-!
# The integrator's transcendental core (S1): the level's question classes

E3: the questions about a level (`li`, `rde` by ℚ-log data, `int`, `pld`, and amendment B's `prde`
and `ld`), their answers (with the semantic no), pessimistic assumptions over every model, meanings
and checkers, `levelClass`; the composed class `Comp T` (E5's class part); `pld_okComplete`.
Amendment B's `prde`/`ld` classes recompute the library's answer (`prdeLib`, `ldLib`; D12), except
`ld`'s `yes`, which is checked semantically; `none` is never accepted. Amendment C's `rdeE`/`dv`
classes (P11a's RDE with an element coefficient, and the in-field derivative) recompute P11a's
answer for `no` (`rdeELib`, `dvLib`) and check solutions directly.

ADR 0036 (signed off by the lead 2026-11-16, draft v3), Appendix A, moved into the library at M1;
amendment B (ADR 0036 §13, signed off by the lead 2026-11-16, draft v3), Appendix C.1;
amendment C (ADR 0036 §14, signed off by the lead 2026-11-17, draft v2 with the re-check's L1
factoring), Appendix D.1.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open scoped Differential

universe u

/-! ## E3: the level's question classes (ADR 0034 §6.1's O2, O3, O4, O5; amended in v3, re-review M1) -/

/-- **E3a.** The questions about level `n`: limited integration (O3), the Risch DE (O4, its `m = 1`
form), integration (O2), and the PLD leaf question (O5). **Amendment B:** the parametric Risch DE
`prde g M rhs` (O4's parametric form: `y′ + g·y = Σ cᵢ·rhsᵢ`, `cᵢ` constant) and the log-derivative
question `ld α` (is `α` a `z′/z`?), checked by recomputation (D12). Their meanings are conditional on
`g` (resp. `α`) having ℚ-log form, `drvs_qlog`'s precondition, as `pld`'s `no` is conditional on
regularity: the bodies ask them with coefficients proved ℚ-log only non-constructively
(`qlog_log_descent`, `ev0_qlog`), so a presentation is not computable (amendment B, §13.3).
**`rde` is presented by ℚ-log data** (v3): `rde c hs g'` asks `y′ + g·y = g'` for the coefficient
`g = rdeCoeff T c hs = c′ + Σ qᵢ·hᵢ′/hᵢ`, computed (route (d)'s precondition, `rdeCoeff_qlog`).
**Amendment C:** the questions P11a's RDE driver `rdeXWith` asks one level down (`rdeExp`,
`derivExp`, the cancellation stages): `rdeE β γ`, the RDE `y′ + β·y = γ` with the coefficient as an
element (`β + k·η₀` is ℚ-log only by `qlog_beta`, non-constructively, so it is not presented), and
`dv γ`, is `γ = v′` for some `v`. Their `no`s are checked by recomputation against P11a's own
procedures (C1, C2), their solutions directly (any correct solution). -/
inductive LQ (n : ℕ) where
  | li (α η : Lvl n)
  | rde (c : Lvl n) (hs : List (ℚ × Lvl n)) (g' : Lvl n)
  | int (a : Lvl n)
  | pld (η α : Lvl n)
  | prde (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
  | ld (α : Lvl n)
  -- amendment C: P11a's RDE with an element coefficient, and the in-field derivative
  | rdeE (β γ : Lvl n)
  | dv (γ : Lvl n)
  deriving DecidableEq

/-- The `rde` coefficient of a ℚ-log presentation (a zero `hᵢ` contributes `0′/0 = 0`). -/
def rdeCoeff {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) : Lvl n :=
  T.D c + (hs.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

/-- **The presented coefficient has ℚ-log form** (zero arguments dropped). -/
theorem rdeCoeff_qlog {n : ℕ} (T : Tower n) (c : Lvl n) (hs : List (ℚ × Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm (rdeCoeff T c hs) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  refine ⟨c, hs.filter (fun p => p.2 ≠ 0), fun p hp => by simpa using (List.mem_filter.mp hp).2, ?_⟩
  unfold rdeCoeff
  congr 1
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    by_cases hp : p.2 = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, ih, map_zero, div_zero, mul_zero, zero_add]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, ih]

/-! ### Amendment B: the library procedures the `prde` and `ld` classes recompute (D12) -/

section AmendB
open Risch.QLog

deriving instance DecidableEq for Risch.Rde.ParamRdeAns
deriving instance DecidableEq for Risch.Rde.LogDerivAns

/-- The key step: on a regular tower, `combFam` leaves no ℚ-log question undecided, so a cited
ℚ-log question is impossible (K1-B3 `b1At_qlog` + `combFam_decides`). -/
theorem not_cited_of_qlog {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : PLDQ T)
    (hq : q.QLog) : ¬ CitedBy combFam q := by
  intro hc
  have hreg' := isRegularTower_prefix T hreg q.j (by have := q.hj; omega)
  have hb := b1At_qlog _ hreg' q.b q.α hq
  exact (combFam_decides _ _ _).2 (Or.inr hb) hc

/-- **B1.** The library's parametric RDE answer (`(drvs combFam T).param`, P11b's driver) when it
cites no question; `none` otherwise. The `prde` checker accepts exactly this (D12). -/
def prdeLib {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n) :
    Option (ParamRdeAns (Lvl n) M) :=
  match (drvs combFam T).param g M rhs with
  | some (a, []) => some a
  | _ => none

/-- **B2.** The library's log-derivative answer (`logDeriv3 combFam`) when it cites no question. -/
def ldLib {n : ℕ} (T : Tower n) (α : Lvl n) : Option (LogDerivAns (Lvl n)) :=
  match logDeriv3 combFam T α with
  | some (a, []) => some a
  | _ => none

/-- **B3. What a parametric answer means**, over every model (P11b's `BelowSpec`, per question):
it passes the check and spans every solution with constant coefficients. -/
def PrdeMeans {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (a : ParamRdeAns (Lvl n) M) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n g) (fun i => emb C n (rhs i)) ∧
      (ParamRdeAns.map (emb C n) a).Spans (emb C n g) (fun i => emb C n (rhs i))

/-- **B4. What a log-derivative answer means**, in the tower's own data (P11b's `LdSpec`). -/
def LdMeans {n : ℕ} (T : Tower n) (α : Lvl n) : LogDerivAns (Lvl n) → Prop
  | .yes z => z ≠ 0 ∧ α = T.D z / z
  | .no => ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z

/-- **B5. `prdeLib` answers on a regular tower, and its answer means what it says**: the driver
never fails (`drvs_param_ne_none`), cites only ℚ-log questions (`drvs_qlog`, the presentation
supplying its precondition), each cited question undecided by `combFam` (`drvs_allCited`), which
`not_cited_of_qlog` excludes; so it cites none, and `drvs_spec` gives the meaning. -/
theorem prdeLib_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (g : Lvl n) (M : ℕ)
    (rhs : Fin M → Lvl n) (hg : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm g) :
    ∃ a, prdeLib T g M rhs = some a ∧ PrdeMeans.{u} T g M rhs a := by
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp
    (drvs_param_ne_none combFam combFam_correct T hreg g rhs)
  have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T hreg q
      ((drvs_qlog combFam T hreg).1 _ _ _ a qs hg hp q hq)
      ((drvs_allCited combFam T).1 _ _ _ a qs hp q hq)
  subst hnil
  refine ⟨a, by unfold prdeLib; rw [hp], fun C _ _ _ => ?_⟩
  obtain ⟨h1, h2⟩ := (drvs_spec C combFam combFam_correct T hreg).1 _ _ _ a [] hp
  exact ⟨h1, h2 (fun q hq => by cases hq)⟩

/-- **B6. `ldLib` answers on a regular tower, and its answer means what it says** (as B5, with
`logDeriv3_ne_none`, `drvs_qlog`'s and `drvs_allCited`'s third clauses, and `logDeriv3_spec`). -/
theorem ldLib_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n)
    (hα : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α) :
    ∃ a, ldLib T α = some a ∧ LdMeans T α a := by
  obtain ⟨⟨a, qs⟩, hp⟩ := Option.ne_none_iff_exists'.mp
    (logDeriv3_ne_none combFam combFam_correct T hreg α)
  have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T hreg q
      ((drvs_qlog combFam T hreg).2.2 _ a qs hα hp q hq)
      ((drvs_allCited combFam T).2.2 _ a qs hp q hq)
  subst hnil
  refine ⟨a, by unfold ldLib; rw [hp], ?_⟩
  have hs' := logDeriv3_spec combFam combFam_correct T hreg α
  rw [hp] at hs'
  cases a with
  | yes z => exact hs'
  | no => exact hs' (fun q hq => by cases hq)

end AmendB

/-! ### Amendment C: P11a's RDE and derivative questions, and the library procedures they recompute -/

section AmendC
open Risch.QLog

/-- **C0.** An answer to `rdeE` or `dv`: a solution, or "no". -/
inductive SolNo (K : Type) where
  | sol (y : K)
  | no
  deriving DecidableEq

/-- `combFam` is a correct element-form oracle in P11a's sense (`OracleCorrectAll` is stronger). -/
theorem combFam_oc : OracleCorrect combFam := combFam_correct.toOracleCorrect

/-- **C1.** The library's answer to `rdeE β γ`: P11a's RDE driver with the library oracle
(`rdeXWith combFam`, the driver `runUcoreWith combFam` calls), on a P11a tower, when it cites no
question; `none` otherwise (and on every other tower, where `rdeXWith` is not specified). -/
def rdeELib {n : ℕ} (T : Tower n) (β γ : Lvl n) : Option (SolNo (Lvl n)) :=
  if T.isLogBelowExpB then
    match rdeXWith combFam T β γ with
    | .sol y => some (.sol y)
    | .no => some .no
    | _ => none
  else none

/-- **C2.** The library's answer to `dv γ`: P11a's derivative oracle `derivXWith combFam`, on a
P11a tower, when it cites no question; `none` otherwise. -/
def dvLib {n : ℕ} (T : Tower n) (γ : Lvl n) : Option (SolNo (Lvl n)) :=
  if T.isLogBelowExpB then
    match derivXWith combFam T γ with
    | .some v => some (.sol v)
    | .none => some .no
    | .undecided _ => none
  else none

/-- **C3. `rdeELib`'s `no` is true** in the tower's own data, on a regular tower (any coefficient:
`rdeXWith_no`, P11a's signed-off driver spec). -/
theorem rdeELib_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
    (h : rdeELib T β γ = some .no) : ¬ ∃ y : Lvl n, T.D y + β * y = γ := by
  unfold rdeELib at h
  split_ifs at h with hT
  split at h
  · cases h
  · exact rdeXWith_no combFam combFam_oc T ((isLogBelowExpB_iff T).mp hT) hreg β γ ‹_›
  · cases h

/-- **C4. `dvLib`'s `no` is true** in the tower's own data, on a regular tower (`rdeDWith_spec`'s
`DerivSpec`). -/
theorem dvLib_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ : Lvl n)
    (h : dvLib T γ = some .no) : ¬ ∃ v : Lvl n, T.D v = γ := by
  unfold dvLib at h
  split_ifs at h with hT
  have hs := (rdeDWith_spec combFam combFam_oc T ((isLogBelowExpB_iff T).mp hT) hreg).2.1 γ
  revert hs
  change Ans3.Spec _ _ _ (derivXWith combFam T γ) → _
  split at h
  · cases h
  · rename_i hd; rw [hd]; exact id
  · cases h

/-- **C5. `rdeELib` answers** on a regular P11a tower when `β` has ℚ-log form: the driver never
fails (`rdeXWith_ne_err`), cites only ℚ-log questions (`rdeDWith_qlog`), each undecided by
`combFam` (`rdeDWith_Q`), which `not_cited_of_qlog` excludes. -/
theorem rdeELib_ne_none {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (β γ : Lvl n) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm β) :
    rdeELib T β γ ≠ none := by
  unfold rdeELib
  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte]
  cases h : rdeXWith combFam T β γ with
  | sol y => simp
  | no => simp
  | err => exact absurd h (rdeXWith_ne_err combFam combFam_oc T hT hreg β γ)
  | undecided qs =>
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs
      (rdeXWith_undecided combFam combFam_oc T hT hreg β γ qs h).1
    exact absurd ((rdeDWith_Q combFam T).1 β γ qs h q hq)
      (not_cited_of_qlog T hreg q ((rdeDWith_qlog combFam T hreg).1 β hβ γ qs h q hq))

/-- **C6. `dvLib` answers** on a regular P11a tower, for every `γ` (the coefficient `0` is ℚ-log:
`rdeDWith_qlog`'s second clause is unconditional). -/
theorem dvLib_ne_none {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (γ : Lvl n) : dvLib T γ ≠ none := by
  unfold dvLib
  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte]
  have hs := (rdeDWith_spec combFam combFam_oc T hT hreg).2.1 γ
  cases h : derivXWith combFam T γ with
  | some v => simp
  | none => simp
  | undecided qs =>
    change Ans3.Spec _ _ _ (derivXWith combFam T γ) at hs
    rw [h] at hs
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hs.1
    exact absurd ((rdeDWith_Q combFam T).2 γ qs h q hq)
      (not_cited_of_qlog T hreg q ((rdeDWith_qlog combFam T hreg).2 γ qs h q hq))

/-- **C6a (amendment C v2, review L1). At a log tower (P11a's log levels) `rdeELib` answers EVERY
`rdeE` question**, with no ℚ-log hypothesis (`rdeDWith_spec`'s third clause, `NoUndec`, and
`rdeXWith_ne_err`; the reviewer's lemma). -/
theorem rdeELib_ne_none_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (β γ : Lvl n) : rdeELib T β γ ≠ none := by
  have hT' := Tower.isLogBelowExp_of_isLogTower T hT
  unfold rdeELib
  simp only [(isLogBelowExpB_iff T).mpr hT', ↓reduceIte]
  cases h : rdeXWith combFam T β γ with
  | sol y => simp
  | no => simp
  | err => exact absurd h (rdeXWith_ne_err combFam combFam_oc T hT' hreg β γ)
  | undecided qs => exact absurd h ((rdeDWith_spec combFam combFam_oc T hT' hreg).2.2 hT β γ qs)

/-- **C7. Level 0 (M3's `base`):** the library answers every `rdeE` and `dv` question at
`ℚ(x)`, with no hypothesis (`rdeBase` cites nothing and never fails; `derivXWith`'s base case
cites nothing). -/
theorem rdeE_dv_base_answers (β γ : Lvl 0) :
    rdeELib Tower.base β γ ≠ none ∧ dvLib Tower.base γ ≠ none := by
  refine ⟨?_, ?_⟩
  · unfold rdeELib
    simp only [show Tower.base.isLogBelowExpB = true from rfl, ↓reduceIte]
    have h1 := (rdeBase_spec.1 β γ).1
    have h2 := rdeBase_spec.2 β γ
    change ¬ rdeBase β γ = .err at h1
    have he : rdeXWith combFam Tower.base β γ = rdeBase β γ := rfl
    rw [he]
    cases h : rdeBase β γ with
    | sol y => simp
    | no => simp
    | err => exact absurd h h1
    | undecided qs => exact absurd h (h2 qs)
  · unfold dvLib
    simp only [show Tower.base.isLogBelowExpB = true from rfl, ↓reduceIte]
    simp only [derivXWith, rdeDWith]
    split
    · simp
    · simp
    · rename_i heq; split at heq <;> cases heq

end AmendC

/-- **Their answers** (v3). Implemented classes (`li`, `rde`, `int`): `some` a solution, checked; or
`none`, the **semantic no**, meaning `Pess` and NEVER accepted by the checker. The leaf `pld` has
both (a negative is the library oracle's `no`, re-checked by recomputation, D12).
**The passed-through-no rules** (re-review M1):
1. implementations never return `.ans none` (its `chk` is false, so it would be passed through and
   cited); their negatives stay explicit `.no` under `ImplSound`;
2. trees and continuations treat a passed-through semantic no (`some none`, from a correct
   strategy) as negative, as they treat `none` (see `spec`).
**Amendment B (v2):** `prde` answers `some` the library's basis (D12, canonical) and `ld` answers
`some yes z` (checked semantically, as `pld`'s yes: any correct `z`, rule 9c (a′); review H1) or
`some no` (the library's, by recomputation, canonical). `none` is the semantic no of the
non-ℚ-log case and is NEVER accepted (review M1), so rule 1 holds for them as written: a question
the library cannot answer uncited is passed through and cited, and with `Pess := False` the
resulting `unknown` claims nothing.
**Amendment C:** `rdeE` and `dv` answer as `ld` does: `some (sol y)` checked directly (any
correct solution, rule 9c (a′)), `some no` the library's (C1, C2, by recomputation, canonical),
`none` NEVER accepted (rule 1 as written). -/
abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
  | .li _ _ => Option (Lvl n × Lvl n)
  | .rde _ _ _ => Option (Lvl n)
  | .int a => Option (TowerIntegralCert T a)
  | .pld _ _ => ExpLogDerivAns (Lvl n)
  | .prde _ M _ => Option (ParamRdeAns (Lvl n) M)
  | .ld _ => Option (LogDerivAns (Lvl n))
  | .rdeE _ _ => Option (SolNo (Lvl n))   -- amendment C
  | .dv _ => Option (SolNo (Lvl n))       -- amendment C

/-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
model `MO C n` (no realization appears). `pld` is in the tower's own data. -/
def LPess {n : ℕ} (T : Tower n) : LQ n → Prop
  | .li α η => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η
  | .rde c hs g' => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n (rdeCoeff T c hs) * y = emb C n g'
  | .int a => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α
  | .prde _ _ _ => False   -- always answered on a regular tower (B5): faithful (D13)
  | .ld _ => False         -- always answered on a regular tower (B6): faithful (D13)
  | .rdeE _ _ => False     -- amendment C: a true answer always exists (C8): faithful (D13)
  | .dv _ => False         -- amendment C: likewise (C8)

/-- **E3b. Meanings** (ADR 0034 §6.3: positive meanings stated before any completeness claim, in
the tower's own data, exactly what the checkers decide; `checkTowerIntegral_sound_gen` carries
`int`'s to every realization). The semantic no means `Pess` (v3). -/
def LOk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Prop
  | .li α η, some (b, c) => T.D c = 0 ∧ α = T.D b + c * η
  | .rde c hs g', some y => T.D y + rdeCoeff T c hs * y = g'
  | .int a, some c => checkTowerIntegral T a c = true
  | .li α η, none => LPess.{u} T (.li α η)
  | .rde c hs g', none => LPess.{u} T (.rde c hs g')
  | .int a, none => LPess.{u} T (.int a)
  | .pld η α, .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | .pld η α, .no => IsRegularTower T →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α)
  | .pld _ _, .undecided => False
  | .prde g M rhs, x => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g) →
      ∃ a, x = some a ∧ PrdeMeans.{u} T g M rhs a
  | .ld α, some (.yes z) => z ≠ 0 ∧ α = T.D z / z          -- v2 (review H1): unconditional
  | .ld α, some .no => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) →
      LdMeans T α .no
  | .ld α, none => IsRegularTower T → (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α) →
      False
  -- amendment C: in the tower's own data, with no ℚ-log condition (C3, C4 hold for every `β`)
  | .rdeE β γ, some (.sol y) => T.D y + β * y = γ
  | .rdeE β γ, some .no => IsRegularTower T → ¬ ∃ y : Lvl n, T.D y + β * y = γ
  | .rdeE _ _, none => IsRegularTower T → T.IsLogBelowExp → False
  | .dv γ, some (.sol v) => T.D v = γ
  | .dv γ, some .no => IsRegularTower T → ¬ ∃ v : Lvl n, T.D v = γ
  | .dv _, none => IsRegularTower T → T.IsLogBelowExp → False

def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
  | .li α η, some (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
  | .rde c hs g', some y => decide (T.D y + rdeCoeff T c hs * y = g')
  | .int a, some c => checkTowerIntegral T a c
  | .li _ _, none => false
  | .rde _ _ _, none => false
  | .int _, none => false
  | .pld η α, .yes m z => decide (z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z)
  | .pld η α, .no => match combFam T η α with | .no => true | _ => false
  | .pld _ _, .undecided => false
  | .prde _ _ _, none => false                                  -- v2 (review M1): rule 1
  | .prde g M rhs, some a => decide (some a = prdeLib T g M rhs)  -- D12: the library's answer
  | .ld α, some (.yes z) => decide (z ≠ 0 ∧ α = T.D z / z)       -- v2 (review H1): as `pld`'s yes
  | .ld α, some .no => decide (ldLib T α = some .no)             -- D12: the library's no
  | .ld _, none => false                                         -- v2 (review M1): rule 1
  -- amendment C: solutions directly (any correct one), `no` by recomputation, `none` never
  | .rdeE β γ, some (.sol y) => decide (T.D y + β * y = γ)
  | .rdeE β γ, some .no => decide (rdeELib T β γ = some .no)
  | .rdeE _ _, none => false
  | .dv γ, some (.sol v) => decide (T.D v = γ)
  | .dv γ, some .no => decide (dvLib T γ = some .no)
  | .dv _, none => false

/-- **E3d.** The level's question class. -/
def levelClass {n : ℕ} (T : Tower n) : Problems where
  Q := LQ n
  A := LA T
  Ok := LOk.{u} T
  chk := LChk T
  chk_sound := by
    intro q a h
    cases q with
    | li α η =>
      rcases a with _ | ⟨b, c⟩
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | rde c hs g' =>
      rcases a with _ | y
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
    | int x =>
      rcases a with _ | c
      · cases h
      · exact h
    | pld η α =>
      cases a with
      | yes m z => simp only [LChk, decide_eq_true_eq] at h; exact h
      | no =>
        intro hreg hη
        have hc := combFam_correct T hreg η α hη
        dsimp only at hc
        cases hcf : combFam T η α with
        | no => rw [hcf] at hc; exact hc
        | yes m z => simp [LChk, hcf] at h
        | undecided => simp [LChk, hcf] at h
      | undecided => cases h
    | prde g M rhs =>
      rcases a with _ | a
      · cases h
      · intro hreg hg
        simp only [LChk, decide_eq_true_eq] at h
        rw [h]; exact prdeLib_spec T hreg g M rhs hg
    | ld α =>
      rcases a with _ | (z | _)
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
      · intro hreg hα
        simp only [LChk, decide_eq_true_eq] at h
        obtain ⟨a, ha, hm⟩ := ldLib_spec T hreg α hα
        rw [h] at ha; cases ha; exact hm
    | rdeE β γ =>   -- amendment C
      rcases a with _ | (y | _)
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
      · intro hreg
        simp only [LChk, decide_eq_true_eq] at h
        exact rdeELib_no T hreg β γ h
    | dv γ =>       -- amendment C
      rcases a with _ | (v | _)
      · cases h
      · simp only [LChk, decide_eq_true_eq] at h; exact h
      · intro hreg
        simp only [LChk, decide_eq_true_eq] at h
        exact dvLib_no T hreg γ h
  Pess := LPess.{u} T

/-- Checker soundness, as a named lemma (`levelClass`'s field). -/
theorem LChk_sound {n : ℕ} (T : Tower n) (q : LQ n) (a : LA T q) (h : LChk T q a = true) :
    LOk.{0} T q a :=
  (levelClass.{0} T).chk_sound q a h

/-- **`none` is never accepted** for `prde` or `ld` (amendment B v2, review M1), on any tower: the
passed-through-no rule 1 holds as written for them (a semantic no is never a checked answer). -/
theorem prde_ld_none_rejected {n : ℕ} (T : Tower n) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (α : Lvl n) : LChk T (.prde g M rhs) none = false ∧ LChk T (.ld α) none = false :=
  ⟨rfl, rfl⟩

/-- **Amendment C: `none` is never accepted** for `rdeE` or `dv` (rule 1 as written). -/
theorem rdeE_dv_none_rejected {n : ℕ} (T : Tower n) (β γ : Lvl n) :
    LChk T (.rdeE β γ) none = false ∧ LChk T (.dv γ) none = false :=
  ⟨rfl, rfl⟩

/-- **Amendment C: an accepted `no` excludes every accepted solution** on a regular tower, for
every `β` (no ℚ-log condition): the outcome kind of `rdeE`/`dv` is canonical. -/
theorem rdeE_no_excludes_sol {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ y : Lvl n)
    (hn : LChk T (.rdeE β γ) (some .no) = true) : LChk T (.rdeE β γ) (some (.sol y)) = false := by
  simp only [LChk, decide_eq_true_eq, decide_eq_false_iff_not] at hn ⊢
  exact fun hy => rdeELib_no T hreg β γ hn ⟨y, hy⟩

theorem dv_no_excludes_sol {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (γ v : Lvl n)
    (hn : LChk T (.dv γ) (some .no) = true) : LChk T (.dv γ) (some (.sol v)) = false := by
  simp only [LChk, decide_eq_true_eq, decide_eq_false_iff_not] at hn ⊢
  exact fun hv => dvLib_no T hreg γ hn ⟨v, hv⟩

/-- **Amendment C: `no` is checked only where the library answers `no`.** -/
theorem rdeE_dv_no_rejected_of_lib {n : ℕ} (T : Tower n) (β γ : Lvl n) :
    (rdeELib T β γ ≠ some .no → LChk T (.rdeE β γ) (some .no) = false) ∧
      (dvLib T γ ≠ some .no → LChk T (.dv γ) (some .no) = false) := by
  constructor <;> intro h <;> simpa [LChk] using h

/-- **Amendment C v2 (review H1): C-1's argument.** On a regular P11a tower at a ℚ-log `β` (that
is, under `QLogQ`), a TRUE `no` is the library's: the library answers (C5), and its answer is not a
solution, which the true `no` excludes (`rdeXWith_sol`). So a `step_decides` tree's `no`, true by
`step_sound`, is accepted: no path invariance is needed. -/
theorem rdeELib_eq_no_of_ok {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (β γ : Lvl n) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β)
    (hn : LOk.{u} T (.rdeE β γ) (some .no)) : rdeELib T β γ = some .no := by
  have hne := rdeELib_ne_none T hT hreg β γ hβ
  unfold rdeELib at hne ⊢
  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte] at hne ⊢
  cases h : rdeXWith combFam T β γ with
  | sol y => exact absurd ⟨y, rdeXWith_sol combFam T β γ y h⟩ (hn hreg)
  | no => rfl
  | err => rw [h] at hne; exact absurd rfl hne
  | undecided qs => rw [h] at hne; exact absurd rfl hne

/-- **Amendment C v2: `dv`'s C-1 argument** (C6 needs no ℚ-log hypothesis). -/
theorem dvLib_eq_no_of_ok {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (γ : Lvl n) (hn : LOk.{u} T (.dv γ) (some .no)) : dvLib T γ = some .no := by
  have hne := dvLib_ne_none T hT hreg γ
  have hs := (rdeDWith_spec combFam combFam_oc T hT hreg).2.1 γ
  unfold dvLib at hne ⊢
  simp only [(isLogBelowExpB_iff T).mpr hT, ↓reduceIte] at hne ⊢
  change Ans3.Spec _ _ _ (derivXWith combFam T γ) at hs
  cases h : derivXWith combFam T γ with
  | some v => rw [h] at hs; exact absurd ⟨v, hs⟩ (hn hreg)
  | none => rfl
  | undecided qs => rw [h] at hne; exact absurd rfl hne

/-- **So under `QLogQ`'s conditions an `rdeE`/`dv` `no` is accepted iff it is true** (canonical, rule 9c (a)). -/
theorem rdeE_dv_no_chk_iff_ok {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n)
    (hT : T.IsLogBelowExp) (hβ : letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β) :
    (LChk T (.rdeE β γ) (some .no) = true ↔ LOk.{u} T (.rdeE β γ) (some .no)) ∧
      (LChk T (.dv γ) (some .no) = true ↔ LOk.{u} T (.dv γ) (some .no)) := by
  refine ⟨⟨fun h _ => rdeELib_no T hreg β γ (by simpa [LChk] using h),
    fun h => by simpa [LChk] using rdeELib_eq_no_of_ok T hT hreg β γ hβ h⟩,
    ⟨fun h _ => dvLib_no T hreg γ (by simpa [LChk] using h),
    fun h => by simpa [LChk] using dvLib_eq_no_of_ok T hT hreg γ h⟩⟩

/-- The empty class (below level 0). -/
def emptyClass : Problems where
  Q := Empty
  A := fun e => e.elim
  Ok := fun e => e.elim
  chk := fun e => e.elim
  chk_sound := fun e => e.elim
  Pess := fun e => e.elim

/-- **E5a.** Everything below level `n`: every lower level's class, nested by `Problems.plus`. -/
def CompBelow : {n : ℕ} → Tower n → Problems
  | 0, .base => emptyClass
  | _, .snoc T _ => Problems.plus (CompBelow T) (levelClass.{u} T)

/-- **E5c. The composed class** of `T` (ADR 0034 §4.1's `Comp T`): citations range over it. -/
abbrev Comp {n : ℕ} (T : Tower n) : Problems := Problems.plus (CompBelow.{u} T) (levelClass.{u} T)

/-- The leaf hypothesis of S27 holds: every `pld` question has a true answer (excluded middle). -/
theorem pld_okComplete {m : ℕ} (T' : Tower m) (η α : Lvl m) :
    ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a := by
  classical
  let _ : Differential (Lvl m) := ⟨T'.D⟩
  by_cases h : IsExpLogDerivElt η α
  · obtain ⟨k, z, hz, he⟩ := h
    exact ⟨.yes k z, hz, he⟩
  · exact ⟨.no, fun _ _ => h⟩

end Risch.S1
