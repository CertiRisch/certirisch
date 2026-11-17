import Risch.Spec.Tower.RdeExpObl
import Risch.Spec.Tower.Invariance
import Risch.Spec.Tower.Obligations

/-!
# The integrator's transcendental core (S1), M3: the implementations of `p11bLevel`

The per-class implementations of a level's questions (E4's `LevelImpl.base`/`step`), built from the
trees of M2 and M3 (`Core`, `Steps`, `Drivers`, `RdeExp`): at each step, the tree of the body the
library runs for that class on that tower (`runUW`, `drvs`, `logDeriv3`, `rdeXWith`/`derivXWith`),
with an `IOut` wrapper per class. Where the library asks nothing at a level (level 0, `runX` and
`limitedIntegrateX` on log towers, P11a's log levels for `rdeE`/`dv`, `rdeE`/`dv` off P11a's class)
the implementation is the library's own answer, `libOut`.

**The wrappers** (ADR 0034 D5: an implementation returns a checked-or-not answer, an explicit `no`
justified by `ImplSound`, or `open`): an answer that cites no question is `.ans`; `int`'s, `li`'s
and `rde`'s uncited `no` is `.no` (their `Pess` is the every-model negative); `prde`/`ld`/`rdeE`/`dv`
have `Pess := False`, so their `no` is an ANSWER (`ld`'s, `rdeE`'s, `dv`'s `some .no`, checked by
recomputation) and they never return `.no`; anything cited, failed or not implemented is `.open_`
(passed through, cited by the composed run).

ADR 0036 (signed off by the lead 2026-11-16), M3; amendments B (§13) and C (§14).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

/-! ## The wrappers -/

section Wrap

variable {n : ℕ} {T : Tower n} {Q : Type}

/-- `int`: a run's result. -/
def intOut {a : Lvl n} : RunResU T → IOut (Option (TowerIntegralCert T a))
  | .int v logs roots => .ans (some ⟨v, logs, roots⟩)
  | .no => .no
  | _ => .open_

/-- `li`: LimitedIntegrate's answer (a `no` only when it cites nothing). -/
def liOut : Option (LIAnswer (Lvl n) × List Q) → IOut (Option (Lvl n × Lvl n))
  | some (.sol b c, _) => .ans (some (b, c))
  | some (.no, []) => .no
  | _ => .open_

/-- `rde`: the RDE's answer (`rdeFromParam` says `no` only when it cites nothing). -/
def rdeOut : RdeOutX T → IOut (Option (Lvl n))
  | .sol y => .ans (some y)
  | .no => .no
  | _ => .open_

/-- `prde`: an uncited basis. -/
def prdeOut {M : ℕ} : Option (ParamRdeAns (Lvl n) M × List Q) → IOut (Option (ParamRdeAns (Lvl n) M))
  | some (a, []) => .ans (some a)
  | _ => .open_

/-- `ld`: an uncited answer (its `no` is an answer, `Pess := False`). -/
def ldOut : Option (LogDerivAns (Lvl n) × List Q) → IOut (Option (LogDerivAns (Lvl n)))
  | some (a, []) => .ans (some a)
  | _ => .open_

/-- `rdeE`: P11a's RDE answer (`no` is an answer). -/
def rdeEOut : RdeOutX T → IOut (Option (SolNo (Lvl n)))
  | .sol y => .ans (some (.sol y))
  | .no => .ans (some .no)
  | _ => .open_

/-- `dv`: P11a's derivative answer (`no` is an answer). -/
def dvOut : Ans3 (Lvl n) Q → IOut (Option (SolNo (Lvl n)))
  | .some v => .ans (some (.sol v))
  | .none => .ans (some .no)
  | .undecided _ => .open_

end Wrap

/-! ## The library's answer, as an implementation that asks nothing -/

/-- **The library's outcome on a level question, wrapped** (level 0, and the levels where the
library asks nothing below). -/
def libOut {n : ℕ} (T : Tower n) : (q : LQ n) → IOut (LA T q)
  | .int a => intOut (runUW combFam T a)
  | .li α η => liOut ((drvs combFam T).li α η)
  | .rde c hs g' => rdeOut (rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g')
  | .pld _ _ => .open_
  | .prde g M rhs => match prdeLib T g M rhs with
    | some a => .ans (some a)
    | none => .open_
  | .ld α => match ldLib T α with
    | some a => .ans (some a)
    | none => .open_
  | .rdeE β γ => rdeELeaf T β γ
  | .dv γ => dvLeaf T γ

/-! ## The trees at a step -/

section Step

variable {n : ℕ} (T : Tower n)

/-- Lift a level-below answer's cited questions to the step (as `drvs` does). -/
def liftAns {X : Type} (s : Step n) (r : Option (X × List (PLDQ T))) :
    Option (X × List (PLDQ (T.snoc s))) :=
  r.map fun r => (r.1, r.2.map (PLDQ.lift s))

/-- The step's parametric RDE tree (`drvs`'s `param` at `T.snoc s`), asking one level down. At a
log step it is `paramPrimX`'s tree with cited questions of the level below, lifted (exactly
`drvs`'s shape, so P11b's specs and Invariance's per-tree lemmas apply). -/
def paramT : (s : Step n) → Lvl (n + 1) → (M : ℕ) → (Fin M → Lvl (n + 1)) →
    Prog (levelClass.{u} T) (Option (ParamRdeAns (Lvl (n + 1)) M × List (PLDQ (T.snoc s))))
  | .log u hu, f, _, g =>
    letI : Differential (Lvl n) := ⟨T.D⟩
    (paramPrimXProg (Q := PLDQ T) (fun {_} => askPrde T) (fun {_} => askLiT T)
      (fun {_} => askLdT T) (T.D u / u) (ofL f) (fun i => ofL (g i))).bind fun r =>
      .ret (liftAns T (.log u hu) r)
  | .exp b0, f, _, g => paramExpXProg T b0 (fun {_} => askPldT T) (fun {_} => askPrde T) f g

/-- **The implementation of a step's questions** (`LevelImpl.step`). -/
def stepImpl : (s : Step n) → Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  | .log u hu, q => match q with
    | .int a =>
      if T.isLogB then .ret (libOut (T.snoc (.log u hu)) (.int a)) else
      (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
        fun r => .ret (intOut r)
    | .li α η =>
      if T.isLogB then .ret (libOut (T.snoc (.log u hu)) (.li α η)) else
      (liFromParamProg (paramT T (.log u hu) 0 2 ![α, -η])).bind fun r => .ret (liOut r)
    | .rde c hs g' =>
      (rdeFromParamProg (paramT T (.log u hu)) (rdeCoeff (T.snoc (.log u hu)) c hs) g').bind
        fun r => .ret (rdeOut r)
    | .pld _ _ => .ret .open_
    | .prde g M rhs => (paramT T (.log u hu) g M rhs).bind fun r => .ret (prdeOut r)
    | .ld α => (ldLogProg T u hu (fun {_} => askLdT T) α).bind fun r => .ret (ldOut r)
    | .rdeE β γ => .ret (rdeELeaf (T.snoc (.log u hu)) β γ)
    | .dv γ => .ret (dvLeaf (T.snoc (.log u hu)) γ)
  | .exp b0, q => match q with
    | .int a =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
          fun r => .ret (intOut r)
      else
        (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
          fun r => .ret (intOut r)
    | .li α η =>
      letI : Differential (Lvl n) := ⟨T.D⟩
      (liFromParamProg ((coreGProg (Q := PLDQ T) (fun {_} => askPrde T) .exp (T.D b0) 0
          ![ofL α, -ofL η] (liReduceExp (T.D b0) ![ofL α, -ofL η])).bind fun r =>
          .ret (liftAns (X := ParamRdeAns (Lvl (n + 1)) 2) T (.exp b0) r))).bind
        fun r => .ret (liOut r)
    | .rde c hs g' =>
      (rdeFromParamProg (paramT T (.exp b0)) (rdeCoeff (T.snoc (.exp b0)) c hs) g').bind
        fun r => .ret (rdeOut r)
    | .pld _ _ => .ret .open_
    | .prde g M rhs => (paramT T (.exp b0) g M rhs).bind fun r => .ret (prdeOut r)
    | .ld α => (ldExpProg T b0 (fun {_} => askPldT T) α).bind fun r => .ret (ldOut r)
    | .rdeE β γ =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (rdeExpProg T b0 (pldT.{u} T) (rdeET.{u} T) (dvT.{u} T) β γ).bind
          fun r => .ret (rdeEOut r)
      else .ret .open_
    | .dv γ =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (derivExpProg T b0 (rdeET.{u} T) (dvT.{u} T) γ).bind fun r => .ret (dvOut r)
      else .ret .open_

end Step

/-- **Level 0's implementation** (`LevelImpl.base`): the library's answer, computed. -/
def baseImpl : Impl emptyClass (levelClass.{u} Tower.base) := fun q => .ret (libOut Tower.base q)

/-! ## The `pld` leaves are passed through (sanity check) -/

theorem stepImpl_pld_open {n : ℕ} (T : Tower n) (s : Step n) (η α : Lvl (n + 1))
    (σ : Strategy (levelClass.{u} T)) : (stepImpl.{u} T s (LQ.pld η α)).eval σ = .open_ := by
  cases s <;> rfl

theorem baseImpl_pld_open (η α : Lvl 0) (σ : Strategy emptyClass) :
    (baseImpl.{u} (LQ.pld η α)).eval σ = .open_ := rfl

/-! ## The library's answer: its `no` is true, its answers are checked, level 0 answers all -/

section LibOut
open Risch.QLog

/-- **A `no` from the library is true in every model** (`int`: `runUW_no`; `li`: `drvs_li_spec`
with nothing cited; `rde`: `rdeFromParam_spec`); the other classes never return `.no`. -/
theorem libOut_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : LQ n)
    (h : libOut T q = .no) : LPess.{u} T q := by
  cases q with
  | int a =>
    intro C _ _ _
    simp only [libOut] at h
    cases hr : runUW combFam T a <;> rw [hr] at h <;> simp only [intOut] at h <;> try cases h
    exact runUW_no C combFam combFam_correct T hreg a hr
  | li α η =>
    intro C _ _ _
    simp only [libOut] at h
    have hs := drvs_li_spec C combFam combFam_correct T hreg α η
    rcases hl : (drvs combFam T).li α η with _ | ⟨r, qs⟩ <;> rw [hl] at h hs
    · cases h
    · cases r <;> (try cases qs) <;> simp only [liOut] at h <;> try cases h
      exact hs (fun q hq => by cases hq)
  | rde c hs g' =>
    intro C _ _ _
    simp only [libOut] at h
    have hsp := rdeFromParam_spec T hreg C (drvs combFam T).param
      (drvs_spec C combFam combFam_correct T hreg).1 (rdeCoeff T c hs) g'
    cases hr : rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' <;> rw [hr] at h hsp <;>
      simp only [rdeOut] at h <;> try cases h
    exact hsp
  | pld _ _ => cases h
  | prde g M rhs => simp only [libOut] at h; split at h <;> cases h
  | ld α => simp only [libOut] at h; split at h <;> cases h
  | rdeE β γ => simp only [libOut, rdeELeaf] at h; split at h <;> cases h
  | dv γ => simp only [libOut, dvLeaf] at h; split at h <;> cases h

/-- **The library's answers are checked answers** on a regular tower. -/
theorem libOut_checked {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : LQ n) (a : LA T q)
    (h : libOut T q = .ans a) : LChk T q a = true := by
  cases q with
  | int x =>
    simp only [libOut] at h
    cases hr : runUW combFam T x <;> rw [hr] at h <;> simp only [intOut] at h <;> try cases h
    exact runUW_int_check combFam T x _ _ _ hr
  | li α η =>
    simp only [libOut] at h
    have hs := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg α η
    rcases hl : (drvs combFam T).li α η with _ | ⟨r, qs⟩ <;> rw [hl] at h hs
    · cases h
    · cases r <;> (try cases qs) <;> simp only [liOut] at h <;> (try cases h) <;>
        simpa [LChk] using hs
  | rde c hs g' =>
    simp only [libOut] at h
    have hsp := rdeFromParam_spec T hreg (AlgebraicClosure ℚ) (drvs combFam T).param
      (drvs_spec (AlgebraicClosure ℚ) combFam combFam_correct T hreg).1 (rdeCoeff T c hs) g'
    cases hr : rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' <;> rw [hr] at h hsp <;>
      simp only [rdeOut] at h <;> try cases h
    simpa [LChk] using hsp
  | pld _ _ => cases h
  | prde g M rhs =>
    simp only [libOut] at h
    split at h <;> cases h
    simp [LChk, *]
  | ld α =>
    simp only [libOut] at h
    split at h <;> cases h
    rename_i a' ha
    cases a' with
    | no => simp [LChk, ha]
    | yes z =>
      have hs := logDeriv3_spec combFam combFam_correct T hreg α
      unfold ldLib at ha
      split at ha <;> cases ha
      rename_i hld
      rw [hld] at hs
      simpa [LChk] using hs
  | rdeE β γ => exact rdeELeaf_checked T β γ a h
  | dv γ => exact dvLeaf_checked T hreg γ a h

/-- **Level 0 answers every implemented question** (`base_decides`): `runX`, LimitedIntegrate and
the RDE never fail or cite there (`PLDQ` at level 0 is empty), and obligations 4 and C7. -/
theorem libOut_base_ne_open (q : LQ 0) (hq : ∀ η α, q ≠ LQ.pld η α) :
    libOut Tower.base q ≠ .open_ := by
  have hemp : ∀ l : List (PLDQ Tower.base), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons p _ => exact absurd p.hj (by omega)
  cases q with
  | int a =>
    have ht := runUW_total combFam combFam_correct Tower.base IsRegularTower.base a
    simp only [libOut]
    cases hr : runUW combFam Tower.base a with
    | int => simp [intOut]
    | no => simp [intOut]
    | undecided qs =>
      have := hemp qs; subst this
      have hu := (runUW_undecided (AlgebraicClosure ℚ) combFam combFam_correct Tower.base
        IsRegularTower.base a [] hr).1
      exact absurd rfl hu
    | internalError => exact absurd hr ht.1
    | notYetImplemented => exact absurd hr ht.2
  | li α η =>
    obtain ⟨r, qs, hl, hr⟩ := drvs_li_total combFam combFam_correct Tower.base IsRegularTower.base α η
    have := hemp qs; subst this
    simp only [libOut, hl]
    cases r <;> simp [liOut] at hr ⊢
  | rde c hs g' =>
    simp only [libOut]
    have hne := rdeFromParam_ne_err (drvs combFam Tower.base).param (rdeCoeff Tower.base c hs) g'
      (drvs_param_ne_none combFam combFam_correct Tower.base IsRegularTower.base _ _)
    cases hr : rdeFromParam (drvs combFam Tower.base).param (rdeCoeff Tower.base c hs) g' with
    | sol => simp [rdeOut]
    | no => simp [rdeOut]
    | undecided qs => exact absurd (hemp qs) (rdeFromParam_qs _ _ _ qs hr).1
    | err => exact absurd hr hne
  | pld η α => exact absurd rfl (hq η α)
  | prde g M rhs =>
    obtain ⟨a, -, ha⟩ := prdeLib_base g M rhs
    simp [libOut, ha]
  | ld α =>
    obtain ⟨a, -, ha⟩ := ldLib_base α
    simp [libOut, ha]
  | rdeE β γ =>
    simp only [libOut, rdeELeaf]
    have := (rdeE_dv_base_answers β γ).1
    split <;> simp_all
  | dv γ =>
    simp only [libOut, dvLeaf]
    have := (rdeE_dv_base_answers γ γ).2
    split <;> simp_all

end LibOut

/-! ## Level 0's fields -/

theorem baseImpl_exact : ImplExact baseImpl.{u} := fun q _ _ _ h =>
  libOut_no Tower.base IsRegularTower.base q h

theorem baseImpl_sound : ImplSound baseImpl.{u} := baseImpl_exact.toSound

/-- **`base_decides`** (in `step_decides`' form, the amendment found during M4): level 0 returns a
checked answer or `.no` (`libOut_checked`, `libOut_base_ne_open`). -/
theorem baseImpl_decides (q : LQ 0) (hq : ∀ η α, q ≠ LQ.pld η α) (σ : Strategy emptyClass)
    (_ : Checked σ) (_ : DecisiveOn σ (baseImpl.{u} q)) :
    (∃ a, (baseImpl.{u} q).eval σ = .ans a ∧ (levelClass.{u} Tower.base).chk q a = true) ∨
      (baseImpl.{u} q).eval σ = .no := by
  have hne := libOut_base_ne_open q hq
  change (∃ a, libOut Tower.base q = .ans a ∧ _) ∨ libOut Tower.base q = .no
  cases h : libOut Tower.base q with
  | ans a => exact .inl ⟨a, rfl, libOut_checked Tower.base IsRegularTower.base q a h⟩
  | no => exact .inr rfl
  | open_ => exact absurd h hne

/-! ## Amendment C's classes at a step: `step_exact`, `step_decides`, `step_qlog(_coeff)` -/

section AmendCFields
open Risch.QLog

variable {n : ℕ} (T : Tower n)

/-- `rdeE`/`dv` never return `.no` (`Pess := False`): exactness holds vacuously. -/
theorem stepImpl_rdeE_dv_ne_no (s : Step n) (σ : Strategy (levelClass.{u} T)) (β γ : Lvl (n + 1)) :
    (stepImpl.{u} T s (.rdeE β γ)).eval σ ≠ .no ∧ (stepImpl.{u} T s (.dv γ)).eval σ ≠ .no := by
  constructor
  · cases s with
    | log u hu => simp only [stepImpl, Prog.eval, rdeELeaf]; split <;> exact nofun
    | exp b0 =>
      simp only [stepImpl]
      split
      · rw [Prog.eval_bind]; simp only [Prog.eval]; unfold rdeEOut; split <;> exact nofun
      · exact nofun
  · cases s with
    | log u hu => simp only [stepImpl, Prog.eval, dvLeaf]; split <;> exact nofun
    | exp b0 =>
      simp only [stepImpl]
      split
      · rw [Prog.eval_bind]; simp only [Prog.eval]; unfold dvOut; split <;> exact nofun
      · exact nofun

/-- **`step_decides` at `rdeE`** (C-1 composed): at a P11a log step the leaf answers (C-4,
`rdeELeaf_ne_open`, checked); at a P11a exp step `rdeExpProg_decides`, wrapped; off P11a's class
`QLogQ` fails. -/
theorem stepImpl_rdeE_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (β γ : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.rdeE β γ) (stepImpl.{u} T s (.rdeE β γ)) := by
  intro hq _ σ hσ hd
  obtain ⟨hT, hβ⟩ := hq
  cases s with
  | log u hu =>
    have hT' : (T.snoc (.log u hu)).IsLogTower := hT
    simp only [stepImpl, Prog.eval]
    cases h : rdeELeaf (T.snoc (.log u hu)) β γ with
    | ans a => exact .inl ⟨a, rfl, rdeELeaf_checked _ β γ a h⟩
    | no => exact absurd h (by simp only [rdeELeaf]; split <;> exact nofun)
    | open_ => exact absurd h (rdeELeaf_ne_open _ hT' hreg β γ)
  | exp b0 =>
    have hb : (T.snoc (.exp b0)).isLogBelowExpB = true := (isLogBelowExpB_iff _).mpr hT
    have hT' : T.IsLogBelowExp := hT
    simp only [stepImpl, hb, ↓reduceIte] at hd ⊢
    have hd' : DecisiveOn σ (rdeExpProg T b0 (pldT.{u} T) (rdeET.{u} T) (dvT.{u} T) β γ) :=
      fun q hq => hd q (by rw [Prog.path_bind]; exact List.mem_append_left _ hq)
    rw [Prog.eval_bind]
    rcases rdeExpProg_decides T b0 hT' hreg σ hσ β γ hβ hd' with ⟨y, he, hy⟩ | ⟨he, hl⟩
    · rw [he]; exact .inl ⟨_, rfl, by simpa [levelClass, LChk] using hy⟩
    · rw [he]; exact .inl ⟨_, rfl, by simpa [levelClass, LChk] using hl⟩

/-- **`step_decides` at `dv`** (as `rdeE`'s; C6 answers at every P11a log step). -/
theorem stepImpl_dv_decides (s : Step n) (hreg : IsRegularTower (T.snoc s)) (γ : Lvl (n + 1)) :
    StepDecidesQ.{u} T s (.dv γ) (stepImpl.{u} T s (.dv γ)) := by
  intro hq _ σ hσ hd
  cases s with
  | log u hu =>
    simp only [stepImpl, Prog.eval]
    cases h : dvLeaf (T.snoc (.log u hu)) γ with
    | ans a => exact .inl ⟨a, rfl, dvLeaf_checked _ hreg γ a h⟩
    | no => exact absurd h (by simp only [dvLeaf]; split <;> exact nofun)
    | open_ => exact absurd h (dvLeaf_ne_open _ hq hreg γ)
  | exp b0 =>
    have hb : (T.snoc (.exp b0)).isLogBelowExpB = true := (isLogBelowExpB_iff _).mpr hq
    have hT' : T.IsLogBelowExp := hq
    simp only [stepImpl, hb, ↓reduceIte] at hd ⊢
    have hd' : DecisiveOn σ (derivExpProg T b0 (rdeET.{u} T) (dvT.{u} T) γ) :=
      fun q hq => hd q (by rw [Prog.path_bind]; exact List.mem_append_left _ hq)
    rw [Prog.eval_bind]
    rcases derivExpProg_decides T b0 hT' hreg σ hσ γ hd' with ⟨v, he, hv⟩ | ⟨he, hl⟩
    · rw [he]; exact .inl ⟨_, rfl, by simpa [levelClass, LChk] using hv⟩
    · rw [he]; exact .inl ⟨_, rfl, by simpa [levelClass, LChk] using hl⟩

/-- **`step_qlog`/`step_qlog_coeff` at `rdeE`/`dv`** (C-3 composed): under EVERY strategy, every
question asked one level down (the leaves included) is `QLogQ`. -/
theorem stepImpl_rdeE_dv_qlogq (s : Step n) (hreg : IsRegularTower (T.snoc s))
    (σ : Strategy (levelClass.{u} T)) (β γ : Lvl (n + 1)) :
    (QLogQ (T.snoc s) (.rdeE β γ) → ∀ q ∈ (stepImpl.{u} T s (.rdeE β γ)).path σ, QLogQ T q) ∧
      (QLogQ (T.snoc s) (.dv γ) → ∀ q ∈ (stepImpl.{u} T s (.dv γ)).path σ, QLogQ T q) := by
  cases s with
  | log u hu =>
    exact ⟨fun _ q hq => (by simp [stepImpl, Prog.path] at hq),
      fun _ q hq => (by simp [stepImpl, Prog.path] at hq)⟩
  | exp b0 =>
    refine ⟨fun ⟨hT, hβ⟩ q hq => ?_, fun hT q hq => ?_⟩
    · have hb : (T.snoc (.exp b0)).isLogBelowExpB = true := (isLogBelowExpB_iff _).mpr hT
      simp only [stepImpl, hb, ↓reduceIte, Prog.path_bind] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact rdeExpProg_qlogq T b0 hT hreg σ β γ hβ q hq
      · simp [Prog.path] at hq
    · have hb : (T.snoc (.exp b0)).isLogBelowExpB = true := (isLogBelowExpB_iff _).mpr hT
      simp only [stepImpl, hb, ↓reduceIte, Prog.path_bind] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact derivExpProg_qlogq T b0 hT σ γ q hq
      · simp [Prog.path] at hq

end AmendCFields

end Risch.S1
