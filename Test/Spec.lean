import Risch.Spec

/-! # ADR 0034 tests (its Appendix B; moved at ADR 0036's M0. The D11 control `irregular_real` moves
with D11 at M1.) -/
namespace Risch.S0.T

open Risch.S0

/-- Toy class: "is `n` even?" Answers are checked verdicts. -/
abbrev Even : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun n b => (b = true ↔ n % 2 = 0)
  chk := fun n b => b == (n % 2 == 0)
  chk_sound := by intro n b h; simp at h; subst h; simp
  Pess := fun n => n % 2 ≠ 0

def honest : Oracle Even := fun (n : ℕ) => some (n % 2 == 0)
def liar : Oracle Even := fun (n : ℕ) => some !(n % 2 == 0)
def silent : Oracle Even := fun _ => none

abbrev R0 := Res Unit Unit
abbrev A0 := Answer Unit Unit ℕ Unit

/-- Ask whether `n` is even; `pos` iff yes. -/
def p1 (n : ℕ) : Prog Even R0 :=
  .ask (n : Even.Q) fun o => match o with
    | some true => .ret (.pos ())
    | _ => .ret .neg

/-- Two questions in sequence: `pos` iff both even. -/
def p2 (a b : ℕ) : Prog Even R0 :=
  .ask (a : Even.Q) fun o => match o with
    | some true => .ask (b : Even.Q) fun o' => match o' with
        | some true => .ret (.pos ())
        | _ => .ret .neg
    | _ => .ret .neg

-- the driver re-checks: a lie is not believed, it is cited
#guard cited honest (p1 4) = []
#guard cited liar (p1 4) = [((4 : ℕ) : Even.Q)]
#guard cited silent (p1 4) = [((4 : ℕ) : Even.Q)]
#guard cited honest (p1 3) = []
-- reports
#guard (report (Ref := Unit) honest (p1 4) : A0) = .integral ()
#guard (report (Ref := Unit) honest (p1 3) : A0) = .notElementary
#guard (report (Ref := Unit) liar (p1 4) : A0) = .unknown [4]
#guard (report (Ref := Unit) silent (p1 3) : A0) = .unknown [3]
-- paths and evaluation
#guard (p2 2 6).path (stratOf honest) = [((2 : ℕ) : Even.Q), ((6 : ℕ) : Even.Q)]
#guard (p2 3 6).path (stratOf honest) = [((3 : ℕ) : Even.Q)]
#guard (p2 2 6).eval (stratOf honest) = .pos ()
#guard (p2 2 5).eval (stratOf honest) = .neg
#guard cited silent (p2 2 6) = [((2 : ℕ) : Even.Q)]
#guard cited (fun (n : ℕ) => if n = 2 then some true else none) (p2 2 6) = [((6 : ℕ) : Even.Q)]
-- bind
#guard ((p1 2).bind (fun r => match r with | .pos _ => p1 8 | r => .ret r)).path (stratOf honest)
  = [((2 : ℕ) : Even.Q), ((8 : ℕ) : Even.Q)]

/-- Level 1 above `Even`: "is `n` divisible by 4?", implemented over `Even`. -/
abbrev By4 : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun n b => (b = true ↔ n % 4 = 0)
  chk := fun n b => b == (n % 4 == 0)
  chk_sound := by intro n b h; simp at h; subst h; simp
  Pess := fun n => n % 4 ≠ 0

/-- A correct implementation: ask `n` even, then `n/2` even; undecided below → `open`. -/
def implGood : Impl Even By4 := fun (n : ℕ) =>
  .ask (n : Even.Q) fun o => match o with
    | some true => .ask ((n / 2 : ℕ) : Even.Q) fun o' => match o' with
        | some b => .ret (.ans b)
        | none => .ret .open_
    | some false => .ret (.ans false)
    | none => .ret .open_

/-- A buggy implementation: always answers "divisible by 4". Wrong answers fail By4's re-check and
are passed through (asked as level-1 questions), not believed. -/
def implBad : Impl Even By4 := fun _ => .ret (.ans true)

def q1 (n : ℕ) : Prog By4 R0 :=
  .ask (n : By4.Q) fun o => match o with
    | some true => .ret (.pos ())
    | _ => .ret .neg

/-- Oracles over the composed class: level-0 questions answered (or not); level-1 pass-through
questions unanswered. -/
def honestP : Oracle (Problems.plus Even By4) := fun q => match q with
  | .inl n => some ((show ℕ from n) % 2 == 0)
  | .inr _ => none
def silentP : Oracle (Problems.plus Even By4) := fun _ => none

abbrev Q01 := (Problems.plus Even By4).Q
abbrev A01 := Answer Unit Unit Q01 Unit

#guard (flatten implGood (q1 8)).eval (stratOf honestP) = .pos ()
#guard (flatten implGood (q1 6)).eval (stratOf honestP) = .neg
#guard (flatten implGood (q1 8)).path (stratOf honestP) = [(.inl (8 : ℕ) : Q01), .inl (4 : ℕ)]
#guard cited honestP (flatten implGood (q1 6)) = []
-- a buggy implementation's wrong positive is re-checked away AND passed through: cited, so unknown
#guard (flatten implBad (q1 6)).eval (stratOf honestP) = .neg
#guard (report (Ref := Unit) honestP (flatten implBad (q1 6)) : A01) = .unknown [.inr (6 : ℕ)]
#guard (flatten implBad (q1 8)).eval (stratOf honestP) = .pos ()
-- undecided below: the level-0 question and the passed-through level-1 question are both cited
#guard cited silentP (flatten implGood (q1 8)) = [(.inl (8 : ℕ) : Q01), .inr (8 : ℕ)]

/-- Two leaf classes in one sum. -/
abbrev Two : Bool → Problems := fun b => if b then Even else By4
def sumOracle : Oracle (Problems.sum Two) := fun _ => none
#guard (cited sumOracle (Prog.inj (Ps := Two) true (p1 4))).length = 1
#guard ((Prog.inj (Ps := Two) true (p1 4)).eval (fun _ => none)) = .neg
#guard ((Prog.inj (Ps := Two) true (p1 4)).eval
  (stratOf (P := Problems.sum Two) (fun q => match q with
    | ⟨true, n⟩ => some (decide ((show ℕ from n) % 2 = 0))
    | ⟨false, _⟩ => none))) = .pos ()


/-! ## Degenerate settings (checklist item 2) -/

-- a program that asks nothing: nothing cited; its verdict stands
#guard cited silent (Prog.ret (.neg : R0) : Prog Even R0) = []
#guard (report (Ref := Unit) silent (Prog.ret (.neg : R0) : Prog Even R0) : A0) = .notElementary
#guard (report (Ref := Unit) silent (Prog.ret (.pos () : R0) : Prog Even R0) : A0) = .integral ()

/-- A class whose checker accepts nothing: every asked question is cited, whatever the oracle. -/
abbrev Never : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun _ _ => False
  chk := fun _ _ => false
  chk_sound := by intro _ _ h; cases h
  Pess := fun _ => True

#guard cited (P := Never) (fun (n : ℕ) => some (n % 2 == 0))
  (.ask ((4 : ℕ) : Never.Q) (fun _ => .ret (.neg : R0))) = [((4 : ℕ) : Never.Q)]

/-- **A broken implementation that never answers** (lead, 2026-11-16: pass-through citation). With
pass-through, its run asks the level-1 question itself; unanswered, it is CITED: the report is
`unknown`, not `notElementary` (v2's wrong verdict is gone). -/
def implNone : Impl Even By4 := fun (n : ℕ) => .ask (n : Even.Q) fun _ => .ret .open_

#guard (flatten implNone (q1 8)).eval (stratOf honestP) = .neg
#guard cited honestP (flatten implNone (q1 8)) = [(.inr (8 : ℕ) : Q01)]
#guard (report (Ref := Unit) honestP (flatten implNone (q1 8)) : A01) = .unknown [.inr (8 : ℕ)]

/-- **A broken implementation that CLAIMS `no`** (explicitly, falsely). Pass-through cannot help: an
explicit `no` is taken as a no, and the run reports a wrong `notElementary` for `8`. Only the proof
obligation `ImplSound` excludes this (`implLiar_not_sound`); it is not checked at run time. -/
def implLiar : Impl Even By4 := fun _ => .ret .no

#guard (report (Ref := Unit) honestP (flatten implLiar (q1 8)) : A01) = .notElementary
#guard cited honestP (flatten implLiar (q1 8)) = []
/-! ## v2: D9 (correct-answer completeness), the iff, exactness, faithful `Pess`, D12 -/

theorem even_okComplete : OkComplete Even := fun n => ⟨n % 2 == 0, by simp⟩

/-- Control: a class whose `Ok` is never satisfied is not `OkComplete` (S9 does not apply). -/
theorem never_not_okComplete : ¬ OkComplete Never := fun h => by
  obtain ⟨a, ha⟩ := h (0 : ℕ); exact ha

/-- D9 exercised: `p1 n` is complete for "n is even". -/
theorem p1_complete (n : ℕ) : CompleteProg (n % 2 = 0) (p1 n) := by
  intro σ hσ hd
  have hq : σ (n : Even.Q) ≠ none := hd _ (by simp [p1, Prog.path])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hq
  have hok := hσ _ _ hb
  simp only [p1, Prog.eval, hb]
  cases b <;> simp_all [Even, Prog.eval]

/-- Control: `p1 3` is NOT complete for the wrong goal `True`. -/
theorem p1_not_complete_true : ¬ CompleteProg True (p1 3) := by
  intro h
  have := (h (stratOf honest) (checked_correct (stratOf_checked honest))
    (fun q hq => by simp_all [p1, Prog.path, stratOf, honest, Even])).1 trivial
  obtain ⟨c, hc⟩ := this
  simp [p1, Prog.eval, stratOf, honest, Even] at hc

/-- S8 instantiated: after `silent`'s run on `p1 3` (an `unknown`), "3 is even" iff every correct
strategy decisive on the path answers `pos` (both false here). -/
example : (3 % 2 = 0 ↔ ∀ τ : Strategy Even, Correct τ → DecisiveOn τ (p1 3) →
    ∃ c, (p1 3).eval τ = .pos c) :=
  (unknown_iff (p1_complete 3) even_okComplete silent).1

theorem even_pessFaithful : PessFaithful Even (fun n => n % 2 = 0) := fun _ => Iff.rfl
-- a question where `Pess` holds and one where it fails (review M7)
#guard decide (Even.Pess (3 : ℕ))
#guard !decide (Even.Pess (4 : ℕ))

/-- `implGood` is exact: it never claims `no` (it answers or passes through). -/
theorem implGood_exact : ImplExact implGood := by
  intro n σ _ _ hno
  revert hno
  simp only [implGood, Prog.eval]
  cases h1 : σ (n : Even.Q) with
  | none => simp [Prog.eval]
  | some b =>
    cases b with
    | false => simp [Prog.eval]
    | true =>
      cases h2 : σ ((n / 2 : ℕ) : Even.Q) <;> simp [Prog.eval, h2]

/-- With pass-through, the never-answering `implNone` is exact (it never claims `no`). -/
theorem implNone_exact : ImplExact implNone := by
  intro n σ _ _ hno; simp [implNone, Prog.eval] at hno

/-- Control: `implLiar` is not sound (it claims `no` for `8`, divisible by 4). -/
theorem implLiar_not_sound : ¬ ImplSound implLiar := by
  intro h
  have := h (8 : ℕ) (stratOf honest) (stratOf_checked honest) (fun _ hq _ => by cases hq) rfl
  simp at this

/-- `flatten_complete` instantiated: the composed run `flatten implGood (q1 n)` is complete. -/
theorem q1_complete (n : ℕ) : CompleteProgE (n % 4 = 0) (q1 n) := by
  intro σ hσ hadm
  simp only [q1]
  cases h : σ (n : By4.Q) with
  | none =>
    have hp : n % 4 ≠ 0 := hadm (n : By4.Q) (by simp [q1, Prog.path]) h
    simp [Prog.eval, h, hp]
  | some b =>
    have hb := hσ _ _ h
    simp only at hb
    cases b <;> simp_all [Prog.eval]

example (n : ℕ) : CompleteProgE (n % 4 = 0) (flatten implGood (q1 n)) :=
  flatten_complete (q1_complete n) implGood_exact

/-- D12: a recomputation class (positives AND negatives recomputed): canonical, and a wrong positive
is rejected (review H3's negative control). -/
abbrev EvenR : Problems :=
  recomputeClass ℕ (fun _ => Bool) (fun n => n % 2 == 0) (fun n b => (b = true ↔ n % 2 = 0))
    (fun n => by simp) (fun n => n % 2 ≠ 0)
#guard EvenR.chk (4 : ℕ) true = true
#guard EvenR.chk (3 : ℕ) true = false   -- a wrong positive is rejected
#guard EvenR.chk (4 : ℕ) false = false  -- a wrong negative is rejected
example : Canonical EvenR := recomputeClass_canonical _ _ _ _ _ _

/-! ## v2.2: decisiveness (review of v2.1, H2) -/

/-- Control: `implNone` does not decide (the reviewer's proof). -/
theorem implNone_not_decides : ¬ ImplDecides implNone := by
  intro h
  rcases h (8 : ℕ) (stratOf honest) (stratOf_checked honest)
      (by intro x hx; simp [implNone, Prog.path, stratOf, honest] at hx ⊢) with ⟨a, ha, -⟩ | hno
  · simp [implNone, Prog.eval] at ha
  · simp [implNone, Prog.eval] at hno

/-- `implBad` is exact (never claims `no`) but does not decide either (its answers fail the check). -/
theorem implBad_exact : ImplExact implBad := by
  intro n σ _ _ hno; simp [implBad, Prog.eval] at hno

/-- Honest control: `implGood` decides. -/
theorem implGood_decides : ImplDecides implGood := by
  intro n0 σ hσ hd
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, n = n0 := ⟨n0, rfl⟩
  have h1ne : σ (n : Even.Q) ≠ none := hd _ (by simp [implGood, Prog.path])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h1ne
  have hbc : b = (n % 2 == 0) := by simpa using hσ _ _ hb
  left
  cases b with
  | false =>
    refine ⟨false, by simp [implGood, Prog.eval, hb], ?_⟩
    have : n % 2 ≠ 0 := by simpa using hbc
    show (false == (n % 4 == 0)) = true
    have : n % 4 ≠ 0 := by omega
    simp [this]
  | true =>
    have hn : n % 2 = 0 := by simpa using hbc.symm
    have h2ne : σ ((n / 2 : ℕ) : Even.Q) ≠ none := hd _ (by simp [implGood, Prog.path, hb])
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h2ne
    have hcc : c = ((n / 2) % 2 == 0) := by simpa using hσ _ _ hc
    refine ⟨c, by simp [implGood, Prog.eval, hb, hc], ?_⟩
    show (c == (n % 4 == 0)) = true
    subst hcc
    have h4 : (n % 4 = 0) ↔ ((n / 2) % 2 = 0) := by omega
    by_cases h : (n / 2) % 2 = 0
    · have h' : n % 4 = 0 := h4.2 h
      simp [h, h']
    · have h' : n % 4 ≠ 0 := fun e => h (h4.1 e)
      simp [h, h']

/-- With the level below answered honestly, `implGood`'s composition passes nothing through (S20). -/
example : ∀ q, Sum.inr q ∉ (flatten implGood (q1 8)).path (stratOf honestP) :=
  no_passthrough implGood_decides (stratOf_checked honestP) (q1 8)
    (fun x _ => by simp [stratOf, honestP])

end Risch.S0.T
