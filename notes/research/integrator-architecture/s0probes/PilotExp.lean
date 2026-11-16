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

def Canonical (P : Problems) : Prop := ∀ q (a b : P.A q), P.chk q a = true → P.chk q b = true → a = b

def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

end Arch2

/-! ## The second pilot: `stepExpR` (convention: every `cases` on the folded goal first) -/

namespace PilotExp

open Risch Risch.P11b Risch.Run Risch.Exp Risch.Rde Arch2
open scoped Differential

universe u

noncomputable section

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)
variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

inductive EQ (n : ℕ) where
  | rde (g g' : Lvl n)
  | down (a : Lvl n)

/-- v2.2 (re-review H1): realization-independent, as a closed statement over EVERY model (no
realization appears; `C'` is bound). A passed-through internal question may be cited, so its `Pess`
must not depend on the realization in which the answer's meaning is read. -/
def rdeNo (g g' : Lvl n) : Prop :=
  ∀ (C' : Type u) [Field C'] [IsAlgClosed C'] [CharZero C'],
    letI : Differential (MO C' n) := ⟨MD C' T'⟩
    ¬ ∃ y : MO C' n, y′ + emb C' n g * y = emb C' n g'

def downNo (a : Lvl n) : Prop :=
  ∀ (C' : Type u) [Field C'] [IsAlgClosed C'] [CharZero C'],
    letI : Differential (MO C' n) := ⟨MD C' T'⟩
    ¬ HasElementaryIntegralAnyConstants (MO C' n) (emb C' n a)

open Classical in
abbrev probs (rde : Lvl n → Lvl n → RdeOutX T')
    (hrno : ∀ g g', rde g g' = .no → rdeNo.{u} T' g g')
    (down : Lvl n → RunResU T') (hdno : ∀ a, down a = .no → downNo.{u} T' a) : Problems where
  Q := EQ n
  A := fun | .rde _ _ => RdeOutX T' | .down _ => RunResU T'
  Ok := fun
    | .rde g g', .no => rdeNo.{u} T' g g'
    | .rde _ _, .sol _ => True
    | .rde _ _, _ => False
    | .down a, .no => downNo.{u} T' a
    | .down _, .int _ _ _ => True
    | .down _, _ => False
  -- v2 (review H3): positives are RECOMPUTED too, so the checker accepts exactly the verified
  -- procedure's answer (canonical; `pilot_canonical`), and a wrong positive is rejected.
  chk := fun
    | .rde g g', .no => decide (rde g g' = .no)
    | .rde g g', .sol y => decide (rde g g' = .sol y)
    | .rde _ _, _ => false
    | .down a, .no => decide (down a = .no)
    | .down a, .int v l r => decide (down a = .int v l r)
    | .down _, _ => false
  chk_sound := by
    intro q a h
    cases q with
    | rde g g' =>
      cases a with
      | no => exact hrno g g' (of_decide_eq_true h)
      | sol y => trivial
      | _ => cases h
    | down a' =>
      cases a with
      | no => exact hdno a' (of_decide_eq_true h)
      | int v l r => trivial
      | _ => cases h
  Pess := fun
    | .rde g g' => rdeNo.{u} T' g g'
    | .down a => downNo.{u} T' a

variable {T' b0 C}
variable {rde : Lvl n → Lvl n → RdeOutX T'} {hrno : ∀ g g', rde g g' = .no → rdeNo.{u} T' g g'}
  {down : Lvl n → RunResU T'} {hdno : ∀ a, down a = .no → downNo.{u} T' a}

/-- A missing answer continues as `no` (the pessimistic assumption). -/
def ansR : Option (RdeOutX T') → RdeOutX T' | some r => r | none => .no
def ansD : Option (RunResU T') → RunResU T' | some r => r | none => .no

/-- Ask the RDE at every exponent, in order. -/
def askAll (η₀ : Lvl n) (a : ℤ → Lvl n) :
    List ℤ → Prog (probs T' rde hrno down hdno) (List (ℤ × RdeOutX T'))
  | [] => .ret []
  | i :: is => .ask (EQ.rde (((i : ℤ) : Lvl n) * η₀) (a i)) fun o =>
      (askAll η₀ a is).bind fun rest => .ret ((i, ansR o) :: rest)

/-- The rest of `stepExpR` after the answers (verbatim, as a function of them). -/
def finish (v₀ : Frac (Lvl n)) (logs : List (ℚ × Frac (Lvl n))) (roots : List (RootSumG (Frac (Lvl n))))
    (rs : List (ℤ × RdeOutX T')) (d : RunResU T') : RunResU (T'.snoc (.exp b0)) :=
  let anyErr := rs.any fun r => match r.2 with | .err => true | _ => false
  let anyNo := rs.any fun r => match r.2 with | .no => true | _ => false
  let qs : List (PLDQ (T'.snoc (.exp b0))) := rs.flatMap fun r => match r.2 with
    | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []
  if anyErr then .internalError else
  match d with
  | .internalError => .internalError
  | .notYetImplemented => .notYetImplemented
  | .no => .no
  | .undecided qd => if anyNo then .no else .undecided (qs ++ qd.map (PLDQ.lift (.exp b0)))
  | .int v' logs' roots' =>
    if anyNo then .no else
    if qs ≠ [] then .undecided qs else
    let vs : List (Frac (Lvl n)) := rs.map fun r => match r.2 with
      | .sol y => Frac.C y * Frac.X ^ r.1 | _ => 0
    .int (toL (v₀ + vs.sum + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
      (roots ++ roots'.map (RootSumG.map Frac.C))

def stepExpRProg (f : Lvl (n + 1)) :
    Prog (probs T' rde hrno down hdno) (RunResU (T'.snoc (.exp b0))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match expLogStage (T'.D b0) (fun R => [R]) (ofL f) with
  | .no => .ret .no
  | .err => .ret .internalError
  | .ok v₀ logs roots s a =>
    (askAll (T'.D b0) a (s.sort (· ≤ ·))).bind fun rs =>
      .ask (EQ.down (a 0)) fun o => .ret (finish (b0 := b0) v₀ logs roots rs (ansD o))

open Classical in
def rdeOf (σ : Strategy (probs T' rde hrno down hdno)) : Lvl n → Lvl n → RdeOutX T' := fun g g' =>
  match σ (EQ.rde g g') with
  | some r => r
  | none => if rdeNo.{u} T' g g' then .no else .err

open Classical in
def downOf (σ : Strategy (probs T' rde hrno down hdno)) : Lvl n → RunResU T' := fun a =>
  match σ (EQ.down a) with
  | some r => r
  | none => if downNo.{u} T' a then .no else .internalError

/-! ### Refinement -/

theorem askAll_eq (σ : Strategy (probs T' rde hrno down hdno)) (η₀ : Lvl n) (a : ℤ → Lvl n) :
    ∀ is, AdmissibleOn σ ((askAll η₀ a is).path σ) →
      (askAll η₀ a is).eval σ = is.map fun (i : ℤ) => (i, rdeOf σ (((i : ℤ) : Lvl n) * η₀) (a i))
  | [], _ => rfl
  | i :: is, hadm => by
    simp only [askAll, Prog.path, Prog.path_bind] at hadm
    simp only [askAll, Prog.eval, Prog.eval_bind, List.map_cons]
    rw [askAll_eq σ η₀ a is (fun q hq => hadm q (List.mem_cons_of_mem _ (List.mem_append_left _ hq)))]
    congr 2
    simp only [rdeOf, ansR]
    cases hs : σ (EQ.rde (((i : ℤ) : Lvl n) * η₀) (a i)) with
    | none =>
      have hp : rdeNo.{u} T' (((i : ℤ) : Lvl n) * η₀) (a i) := hadm _ (List.mem_cons_self ..) hs
      simp [hp]
    | some r => rfl

theorem path_askAll_sub (σ : Strategy (probs T' rde hrno down hdno)) (η₀ : Lvl n) (a : ℤ → Lvl n)
    (is : List ℤ) (k : List (ℤ × RdeOutX T') → Prog (probs T' rde hrno down hdno) R) :
    (askAll η₀ a is).path σ ⊆ ((askAll η₀ a is).bind k).path σ := by
  rw [Prog.path_bind]; exact List.subset_append_left _ _

set_option maxHeartbeats 4000000 in
theorem eval_eq (σ : Strategy (probs T' rde hrno down hdno)) (hσ : Checked σ) (f : Lvl (n + 1))
    (hadm : AdmissibleOn σ ((stepExpRProg (b0 := b0) f).path σ)) :
    (stepExpRProg (b0 := b0) f).eval σ = stepExpR T' b0 (rdeOf σ) (downOf σ) f := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hls : expLogStage (T'.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpRProg stepExpR; simp only [hls]; rfl
  | err => unfold stepExpRProg stepExpR; simp only [hls]; rfl
  | ok v₀ logs roots s a =>
    have hadm' := hadm
    unfold stepExpRProg at hadm'
    simp only [hls, Prog.path_bind] at hadm'
    have hall := askAll_eq σ (T'.D b0) a (s.sort (· ≤ ·))
      (fun q hq => hadm' q (List.mem_append_left _ hq))
    rw [hall] at hadm'
    simp only [Prog.path] at hadm'
    have hd : ansD (σ (EQ.down (a 0))) = downOf σ (a 0) := by
      simp only [ansD, downOf]
      cases hs : σ (EQ.down (a 0)) with
      | none =>
        have hp : downNo.{u} T' (a 0) := hadm' _ (List.mem_append_right _ (List.mem_cons_self ..)) hs
        simp [hp]
      | some r => rfl
    unfold stepExpRProg stepExpR
    simp only [hls, Prog.eval_bind, hall, Prog.eval, hd]
    rfl

/-! ### Soundness in the model -/

def spec (f : Lvl (n + 1)) : Spec (RunResU (T'.snoc (.exp b0))) where
  isNeg := fun r => r = .no
  Ok := fun r => r = .no →
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)

theorem stepExpRProg_sound (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    SoundProg (spec (T' := T') (b0 := b0) (C := C) f)
      (stepExpRProg (rde := rde) (hrno := hrno) (down := down) (hdno := hdno) (b0 := b0) f) := by
  refine ⟨fun σ _ hneg h => absurd h hneg, fun σ hσ hadm => ?_⟩
  rw [eval_eq σ hσ f hadm]
  intro hno
  refine (stepExpR_sound T' b0 C hreg (rdeOf σ) ?_ ?_ (downOf σ) ?_ ?_ f).1 hno
  · intro g g' h
    simp only [rdeOf] at h
    cases hs : σ (EQ.rde g g') with
    | none => rw [hs] at h; split_ifs at h with hp; exact hp C
    | some r =>
      rw [hs] at h; subst h
      exact (probs T' rde hrno down hdno).chk_sound (EQ.rde g g') .no (hσ _ _ hs) C
  · intro g g' qs h
    simp only [rdeOf] at h
    cases hs : σ (EQ.rde g g') with
    | none => rw [hs] at h; split_ifs at h
    | some r => rw [hs] at h; subst h; exact absurd (hσ _ _ hs) (by simp)
  · intro a h
    simp only [downOf] at h
    cases hs : σ (EQ.down a) with
    | none => rw [hs] at h; split_ifs at h with hp; exact hp C
    | some r =>
      rw [hs] at h; subst h
      exact (probs T' rde hrno down hdno).chk_sound (EQ.down a) .no (hσ _ _ hs) C
  · intro a qs h
    simp only [downOf] at h
    cases hs : σ (EQ.down a) with
    | none => rw [hs] at h; split_ifs at h
    | some r => rw [hs] at h; subst h; exact absurd (hσ _ _ hs) (by simp)

/-! ### Canonicity (review H3) -/

theorem pilot_canonical : Canonical (probs T' rde hrno down hdno) := by
  intro q a b ha hb
  cases q with
  | rde g g' =>
    cases a <;> cases b <;> simp_all
  | down x =>
    cases a <;> cases b <;> simp_all

/-! ### Negative controls -/
/-- A wrong positive is rejected: a solution the verified RDE procedure did not return. -/
example (g g' y : Lvl n) (h : rde g g' ≠ .sol y) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') (.sol y) = false := by simp [h]
/-- A wrong integral is rejected. -/
example (a v : Lvl n) (l : List (ℚ × Lvl n)) (r : List (RootSumX n)) (h : down a ≠ .int v l r) :
    (probs T' rde hrno down hdno).chk (EQ.down a) (.int v l r) = false := by simp [h]
example (g g' : Lvl n) : (probs T' rde hrno down hdno).chk (EQ.rde g g') .err = false := rfl
example (g g' : Lvl n) (qs : List (PLDQ T')) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') (.undecided qs) = false := rfl
example (g g' : Lvl n) (h : rde g g' ≠ .no) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') .no = false := by simp [h]

end

end PilotExp

#print axioms PilotExp.stepExpRProg_sound
#print axioms PilotExp.eval_eq
