/-
The one-level pilot (ARCHITECTURE.md v2 §2.7; lead, 2026-11-15). Scratch only, never merged.

Re-express `stepLogW`'s spec in Compose2's model:
* the level-`n` question classes `li α` (LimitedIntegrate against `η₀ = Du/u`) and `down a`
  (integration one level down), with Spec-typed answers checked on both sides;
* `stepLogW` as a decision tree `stepLogWProg` over those questions;
* **refinement**: under any checked, admissible strategy, the tree's result is `stepLogW`'s result
  for callbacks built from the strategy (`eval_eq`);
* **soundness in the model** (`stepLogWProg_sound : SoundProg …`), from the existing
  `stepLogW_sound`, with no new mathematics.
Measured: the lines and the proof effort (see the report).
-/
import Risch.P11b.Spec.RunWAll

/-! ## Compose2's core (inlined: a scratch file cannot import another scratch file) -/

namespace Arch2

structure Problems where
  Q : Type
  A : Q → Type
  Ok : (q : Q) → A q → Prop
  chk : (q : Q) → A q → Bool
  chk_sound : ∀ q a, chk q a = true → Ok q a
  Pess : Q → Prop

inductive Prog (P : Problems) (R : Type) where
  | ret : R → Prog P R
  | ask : (q : P.Q) → (Option (P.A q) → Prog P R) → Prog P R

variable {P : Problems} {R S : Type}

abbrev Strategy (P : Problems) := (q : P.Q) → Option (P.A q)

namespace Prog
def eval (σ : Strategy P) : Prog P R → R
  | ret r => r
  | ask q k => eval σ (k (σ q))
def path (σ : Strategy P) : Prog P R → List P.Q
  | ret _ => []
  | ask q k => q :: path σ (k (σ q))
def bind : Prog P R → (R → Prog P S) → Prog P S
  | ret r, f => f r
  | ask q k, f => ask q (fun o => bind (k o) f)
theorem eval_ask (σ : Strategy P) (q : P.Q) (k : Option (P.A q) → Prog P R) :
    (ask q k).eval σ = (k (σ q)).eval σ := rfl
theorem eval_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).eval σ = (f (p.eval σ)).eval σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ q)
theorem path_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).path σ = p.path σ ++ (f (p.eval σ)).path σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => simp [bind, path, eval, ih]
end Prog

def Checked (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.chk q a = true
def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → P.Pess q

structure Spec (R : Type) where
  isNeg : R → Prop
  Ok : R → Prop

def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

end Arch2

/-! ## The pilot -/

namespace Pilot

open Risch Risch.P11b Risch.Run Risch.Exp Risch.Rde Arch2
open scoped Differential

universe u

noncomputable section

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

/-- The level-`n` questions `stepLogW` asks. -/
inductive LQ (n : ℕ) where
  | li (α : Lvl n)
  | down (a : Lvl n)

/-- The meaning of LimitedIntegrate's `no` at `α` (exactly `stepLogW_sound`'s `hLI`). -/
def liNo (α : Lvl n) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T'⟩
  ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n (T'.D u / u)

/-- The meaning of integration's `no` at `a` (exactly `hdno`). -/
def downNo (a : Lvl n) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T'⟩
  ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)

open Classical in
/-- **The question classes, Spec-typed and checked on both sides.** The level below is the
verified implementation `(LI, down)` with its specs (`hLI`, `hdno`). A `no` is checked by
*recomputation*: the checker accepts exactly the answer the verified procedure gives, so the
checker is canonical (Compose2's `cited_invariant` applies). A positive answer is accepted as is:
`ippLoop3` re-checks a `sol` itself (`ippCheckX`), and an `int` is checked at the top
(`checkTowerIntegral`), as in `stepLogW_sound`, which states only `no`/`undecided`. -/
abbrev probs (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (hLI : ∀ α qs, LI α (T'.D u / u) = some (.no, qs) → (∀ q ∈ qs, ¬ q.Holds) → liNo T' u C α)
    (down : Lvl n → RunResU T') (hdno : ∀ a, down a = .no → downNo T' C a) : Problems where
  Q := LQ n
  A := fun | .li _ => LIAnswer (Lvl n) | .down _ => RunResU T'
  Ok := fun
    | .li α, .no => liNo T' u C α
    | .li _, .sol _ _ => True
    | .li _, .fail => False
    | .down a, .no => downNo T' C a
    | .down _, .int _ _ _ => True
    | .down _, _ => False
  chk := fun
    | .li α, .no => decide (LI α (T'.D u / u) = some (.no, []))
    | .li _, .sol _ _ => true
    | .li _, .fail => false
    | .down a, .no => decide (down a = .no)
    | .down _, .int _ _ _ => true
    | .down _, _ => false
  chk_sound := by
    intro q a h
    cases q with
    | li α =>
      cases a with
      | no => exact hLI α [] (of_decide_eq_true h) (by simp)
      | sol b c => trivial
      | fail => cases h
    | down a' =>
      cases a with
      | no => exact hdno a' (of_decide_eq_true h)
      | int v l r => trivial
      | _ => cases h
  Pess := fun
    | .li α => liNo T' u C α
    | .down a => downNo T' C a

variable {T' u C}
variable {LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))}
  {hLI : ∀ α qs, LI α (T'.D u / u) = some (.no, qs) → (∀ q ∈ qs, ¬ q.Holds) → liNo T' u C α}
  {down : Lvl n → RunResU T'} {hdno : ∀ a, down a = .no → downNo T' C a}

/-- `ippLoop3` as a decision tree: one `li` question per round; a missing answer continues as
`no` (the pessimistic assumption). -/
def ippProg (η₀ : Lvl n) :
    ℕ → Poly (Lvl n) → Frac (Lvl n) → Prog (probs T' u C LI hLI down hdno) (Ipp3 (Lvl n) (PLDQ T'))
  | 0, _, _ => .ret .err
  | fuel + 1, p, acc =>
    letI : Differential (Lvl n) := ⟨T'.D⟩
    if p.natDegree = 0 then .ret (.done (p.coeff 0) acc) else
    .ask (LQ.li p.leadingCoeff) fun
      | some (.sol b c) =>
        if ippCheckX η₀ p b c then
          ippProg η₀ fuel (ippNextX η₀ p b c) (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
        else .ret .err
      | some .no => .ret .no
      | some .fail => .ret .err
      | none => .ret .no

/-- The continuation after the IPP loop: one `down` question (named, so proofs can unfold it
without rewriting inside `stepLogW`'s body). -/
def downK (v₀ : Frac (Lvl n)) (logs : List (ℚ × Frac (Lvl n))) (roots : List (RootSumG (Frac (Lvl n))))
    (acc : Frac (Lvl n)) :
    Option (RunResU T') → Prog (probs T' u C LI hLI down hdno) (RunResU (T'.snoc (.log u hu)))
  | some (.int v' logs' roots') =>
    .ret (.int (toL (v₀ + acc + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
      (roots ++ roots'.map (RootSumG.map Frac.C)))
  | some .no => .ret .no
  | some _ => .ret .internalError
  | none => .ret .no

/-- `stepLogW` as a decision tree. -/
def stepLogWProg (f : Lvl (n + 1)) :
    Prog (probs T' u C LI hLI down hdno) (RunResU (T'.snoc (.log u hu))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  match logStage η₀ (ofL f) with
  | .no => .ret .no
  | .err => .ret .internalError
  | .ok v₀ logs roots p =>
    (ippProg η₀ (p.natDegree + 1) p 0).bind fun
      | .no => .ret .no
      | .err => .ret .internalError
      | .undecided qs => .ret (.undecided (qs.map (PLDQ.lift (.log u hu))))
      | .done a₀ acc => .ask (LQ.down a₀) (downK (hu := hu) v₀ logs roots acc)

open Classical in
/-- Callbacks built from a strategy: a checked answer as is; a missing one as `no` when the
pessimistic assumption holds (and as an error otherwise, which admissibility excludes on the path). -/
def liOf (σ : Strategy (probs T' u C LI hLI down hdno)) :
    Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')) := fun α _ =>
  match σ (LQ.li α) with
  | some a => some (a, [])
  | none => if liNo T' u C α then some (.no, []) else none

open Classical in
def downOf (σ : Strategy (probs T' u C LI hLI down hdno)) : Lvl n → RunResU T' := fun a =>
  match σ (LQ.down a) with
  | some r => r
  | none => if downNo T' C a then .no else .internalError

/-! ### Refinement: the tree computes `stepLogW` with those callbacks -/

theorem ipp_eq (σ : Strategy (probs T' u C LI hLI down hdno)) (hσ : Checked σ) (η₀ : Lvl n) :
    ∀ fuel p acc, AdmissibleOn σ ((ippProg η₀ fuel p acc).path σ) →
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (ippProg η₀ fuel p acc).eval σ = ippLoop3 η₀ (fun lc => liOf σ lc η₀) fuel p acc
  | 0, p, acc, _ => by simp [ippProg, Prog.eval, ippLoop3]
  | fuel + 1, p, acc, hadm => by
    letI : Differential (Lvl n) := ⟨T'.D⟩
    by_cases h0 : p.natDegree = 0
    · simp [ippProg, h0, Prog.eval, ippLoop3]
    · have hq : AdmissibleOn σ ((ippProg η₀ (fuel + 1) p acc).path σ) := hadm
      simp only [ippProg, h0, ite_false, Prog.path] at hadm
      simp only [ippProg, h0, ite_false, Prog.eval, ippLoop3, liOf]
      cases hs : σ (LQ.li p.leadingCoeff) with
      | none =>
        have hp : liNo T' u C p.leadingCoeff := hadm _ (List.mem_cons_self ..) hs
        simp [hp, Prog.eval]
      | some a =>
        cases a with
        | sol b c =>
          simp only
          split_ifs with hc
          · apply ipp_eq σ hσ η₀ fuel
            intro q hq' hn
            exact hadm q (by simp only [hs] at hq' ⊢; exact List.mem_cons_of_mem _ (by simpa [hc] using hq')) hn
          · rfl
        | no => rfl
        | fail => rfl

set_option maxHeartbeats 4000000 in
theorem eval_eq (σ : Strategy (probs T' u C LI hLI down hdno)) (hσ : Checked σ) (f : Lvl (n + 1))
    (hadm : AdmissibleOn σ ((stepLogWProg (hu := hu) f).path σ)) :
    (stepLogWProg (hu := hu) f).eval σ = stepLogW T' u hu (liOf σ) (downOf σ) f := by
  unfold stepLogWProg at hadm ⊢
  unfold stepLogW
  dsimp only at hadm ⊢
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  generalize logStage (T'.D u / u) (ofL f) = r at hadm ⊢
  cases r with
  | no => rfl
  | err => rfl
  | ok v₀ logs roots p =>
    dsimp only at hadm ⊢
    rw [Prog.path_bind] at hadm
    have hipp := ipp_eq σ hσ (T'.D u / u) (p.natDegree + 1) p 0
      (fun q hq => hadm q (List.mem_append_left _ hq))
    have hadm2 := fun q hq => hadm q (List.mem_append_right _ hq)
    rw [hipp] at hadm2
    rw [Prog.eval_bind, hipp]
    generalize ippLoop3 (T'.D u / u) (fun lc => liOf σ lc (T'.D u / u)) (p.natDegree + 1) p 0 = r2
      at hadm2 ⊢
    cases r2 with
    | no => rfl
    | err => rfl
    | undecided qs => rfl
    | done a₀ acc =>
      -- No `simp`/`rw` on this goal: it contains `stepLogW`'s own `.int` term, type-correct only up
      -- to `Lvl (n + 1) = Frac (Lvl n)` (semireducible), so rewrite motives fail. Instead: term-mode
      -- steps, `delta`, `generalize`, `cases` on variables, and `rfl`.
      refine (Prog.eval_ask σ _ _).trans ?_
      have hadm3 : σ (LQ.down a₀) = none → downNo T' C a₀ :=
        fun hs => hadm2 _ (by exact List.mem_cons_self ..) hs
      have hc : ∀ r, σ (LQ.down a₀) = some r →
          (probs T' u C LI hLI down hdno).chk (LQ.down a₀) r = true := fun r hs => hσ _ _ hs
      delta downOf
      dsimp only
      revert hadm3 hc
      generalize σ (LQ.down a₀) = o
      intro hadm3 hc
      cases o with
      | none =>
        classical
        generalize hw : (if downNo T' C a₀ then (RunResU.no : RunResU T') else RunResU.internalError) = w
        rw [ite_eq_left_iff.mpr (fun h => absurd (hadm3 rfl) h)] at hw
        subst hw
        rfl
      | some r =>
        cases r with
        | int v l rr => rfl
        | no => rfl
        | _ => exact absurd (hc _ rfl) (by simp)

/-! ### Soundness in the model -/

/-- What a result claims (as `stepLogW_sound` states it: the `no` side). -/
def spec (f : Lvl (n + 1)) : Spec (RunResU (T'.snoc (.log u hu))) where
  isNeg := fun r => r = .no
  Ok := fun r => r = .no →
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)

theorem stepLogWProg_sound (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    SoundProg (spec (T' := T') (u := u) (hu := hu) (C := C) f)
      (stepLogWProg (LI := LI) (hLI := hLI) (down := down) (hdno := hdno) (hu := hu) f) := by
  refine ⟨fun σ _ hneg h => absurd h hneg, fun σ hσ hadm => ?_⟩
  rw [eval_eq hu σ hσ f hadm]
  intro hno
  refine (stepLogW_sound T' u hu C hreg (liOf σ) ?_ (downOf σ) ?_ ?_ f).1 hno
  · -- hLI for the strategy's callbacks: a checked `no` (its `Ok`), or the pessimistic assumption
    intro α qs h _
    simp only [liOf] at h
    cases hs : σ (LQ.li α) with
    | none =>
      rw [hs] at h
      split_ifs at h with hp
      · exact hp
    | some a =>
      rw [hs] at h
      cases a with
      | no => exact (probs T' u C LI hLI down hdno).chk_sound (LQ.li α) .no (hσ _ _ hs)
      | sol b c => cases h
      | fail => cases h
  · intro a h
    simp only [downOf] at h
    cases hs : σ (LQ.down a) with
    | none =>
      rw [hs] at h
      split_ifs at h with hp
      · exact hp
    | some r =>
      rw [hs] at h
      subst h
      exact (probs T' u C LI hLI down hdno).chk_sound (LQ.down a) .no (hσ _ _ hs)
  · intro a qs h
    simp only [downOf] at h
    cases hs : σ (LQ.down a) with
    | none =>
      rw [hs] at h
      split_ifs at h
    | some r =>
      rw [hs] at h
      subst h
      exact absurd (hσ _ _ hs) (by simp [probs])

/-! ### Negative controls (rule 9): the checker rejects what it must -/

example (α : Lvl n) : (probs T' u C LI hLI down hdno).chk (LQ.li α) .fail = false := rfl
example (a : Lvl n) (qs : List (PLDQ T')) :
    (probs T' u C LI hLI down hdno).chk (LQ.down a) (.undecided qs) = false := rfl
example (a : Lvl n) : (probs T' u C LI hLI down hdno).chk (LQ.down a) .internalError = false := rfl
/-- A `no` that the verified procedure did not give is rejected (canonical checker). -/
example (a : Lvl n) (h : down a ≠ .no) :
    (probs T' u C LI hLI down hdno).chk (LQ.down a) .no = false := by
  simp [h]
/-- A strategy that hands out an `internalError` for a `down` question is not `Checked`. -/
example (a : Lvl n) (σ : Strategy (probs T' u C LI hLI down hdno))
    (hs : σ (LQ.down a) = some .internalError) : ¬ Checked σ := fun hσ => by
  have := hσ _ _ hs; simp at this

end

end Pilot

#print axioms Pilot.stepLogWProg_sound
#print axioms Pilot.eval_eq
