/-
Architecture spike prototype P1 (scratch only; not for the library).

Question: can "a level answers questions for the level above" be stated once, generically, so that
(a) soundness of an integrator built from lower-level answers follows from per-stage soundness,
(b) an `unknown` at the top cites only *leaf* questions, and only questions the run itself asked
    (rule 9c by construction: a program computes its questions from its input), and
(c) the composition of levels (flattening) preserves (a) and (b)?

Model: a run is a decision tree (`Prog`) over the questions of one problem class. A program never
sees the difference between `no` and `undecided`: both arrive as `none`. The driver records which
`none`s were undecided (the cited questions). Positive answers carry witnesses that are re-checked.
-/
import Mathlib.Data.List.Basic

namespace Arch

/-- A problem class: questions, yes-witnesses, the meaning of a question, and a checker. -/
structure Problems where
  Q : Type
  W : Q → Type
  Holds : Q → Prop
  check : (q : Q) → W q → Bool
  check_sound : ∀ q w, check q w = true → Holds q

/-- A decision tree asking questions of `P`. -/
inductive Prog (P : Problems) (R : Type) where
  | ret : R → Prog P R
  | ask : (q : P.Q) → (Option (P.W q) → Prog P R) → Prog P R

variable {P P₀ P₁ : Problems} {R S : Type}

/-- How a run answers: some witness, or nothing (`no` or `undecided`, indistinguishable). -/
abbrev Strategy (P : Problems) := (q : P.Q) → Option (P.W q)

namespace Prog

def eval (σ : Strategy P) : Prog P R → R
  | ret r => r
  | ask q k => eval σ (k (σ q))

/-- The questions asked along the path that `σ` selects. -/
def path (σ : Strategy P) : Prog P R → List P.Q
  | ret _ => []
  | ask q k => q :: path σ (k (σ q))

def bind : Prog P R → (R → Prog P S) → Prog P S
  | ret r, f => f r
  | ask q k, f => ask q (fun o => bind (k o) f)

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

/-- Every witness the strategy hands out passes the checker. -/
def Checked (σ : Strategy P) : Prop := ∀ q w, σ q = some w → P.check q w = true

/-- On the questions in `qs`, `none` is only given to false questions. -/
def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → ¬ P.Holds q

/-- What a result claims. Positive results must hold under any checked strategy (they rest on
witnesses only); negative results need every `none` on the path to be a true `no`. -/
structure Spec (R : Type) where
  isNeg : R → Prop
  Ok : R → Prop

def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

/-! ### Oracles and the driver -/

inductive Ans (P : Problems) (q : P.Q) where
  | yes (w : P.W q)
  | no
  | undecided

/-- A sound oracle says `no` only to false questions; its `yes` witnesses are re-checked. -/
def OracleSound (O : (q : P.Q) → Ans P q) : Prop := ∀ q, O q = .no → ¬ P.Holds q

/-- The strategy an oracle induces: checked witnesses pass, everything else becomes `none`. -/
def stratOf (O : (q : P.Q) → Ans P q) : Strategy P := fun q =>
  match O q with
  | .yes w => if P.check q w then some w else none
  | _ => none

/-- A question is cited when the oracle neither refuted it nor gave a passing witness. -/
def citedQ (O : (q : P.Q) → Ans P q) (q : P.Q) : Prop :=
  stratOf O q = none ∧ O q ≠ .no

theorem stratOf_checked (O : (q : P.Q) → Ans P q) : Checked (stratOf O) := by
  intro q w h
  unfold stratOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- The result of a run, with its cited questions (those on the path that the oracle left open). -/
noncomputable def cited (O : (q : P.Q) → Ans P q) (p : Prog P R) : List P.Q := by
  classical
  exact (p.path (stratOf O)).filter (fun q => decide (citedQ O q))

/-- **Positive answers never depend on the oracle's soundness.** -/
theorem run_pos {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : (q : P.Q) → Ans P q)
    (hneg : ¬ sp.isNeg (p.eval (stratOf O))) : sp.Ok (p.eval (stratOf O)) :=
  hp.1 _ (stratOf_checked O) hneg

/-- **The `unknown` soundness shape** (P11b's `risch_unknown_sound`, generically): if every
question the run left open is in fact false, the run's (negative) result holds. With no cited
question this is plain soundness of a negative answer. -/
theorem run_sound_of_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p)
    (O : (q : P.Q) → Ans P q) (hO : OracleSound O)
    (hc : ∀ q ∈ p.path (stratOf O), citedQ O q → ¬ P.Holds q) :
    sp.Ok (p.eval (stratOf O)) := by
  refine hp.2 _ (stratOf_checked O) ?_
  intro q hq hnone
  by_cases hno : O q = .no
  · exact hO q hno
  · exact hc q hq ⟨hnone, hno⟩

/-! ### Composition: answering the questions of level 1 by programs over level 0 -/

/-- Re-check a level-1 witness (a lower level's yes is never trusted unchecked). -/
def recheck (q : P₁.Q) : Option (P₁.W q) → Option (P₁.W q)
  | some w => if P₁.check q w then some w else none
  | none => none

/-- An implementation of level 1's questions by programs over level 0. -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (Option (P₁.W q))

/-- Its soundness: if, under an admissible level-0 strategy, the implementation produces no
witness that passes level 1's checker, the question is false. (Prototype finding: the contract
must be stated *after* re-checking; "returns `none`" alone is too weak, since a lower level may
hand up a witness that the upper checker rejects, and the composed run then treats it as `none`.) -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    recheck q ((impl q).eval σ) = none → ¬ P₁.Holds q

/-- Flatten a level-1 program into a level-0 program. -/
def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog P₀ R
  | .ret r => .ret r
  | .ask q k => (impl q).bind (fun o => flatten impl (k (recheck q o)))

/-- The level-1 strategy induced by a level-0 strategy through `impl`. -/
def lift (impl : Impl P₀ P₁) (σ : Strategy P₀) : Strategy P₁ :=
  fun q => recheck q ((impl q).eval σ)

theorem lift_checked (impl : Impl P₀ P₁) (σ : Strategy P₀) : Checked (lift impl σ) := by
  intro q w h
  unfold lift recheck at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem eval_flatten (impl : Impl P₀ P₁) (σ : Strategy P₀) (p : Prog P₁ R) :
    (flatten impl p).eval σ = p.eval (lift impl σ) := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    simp only [flatten, Prog.eval_bind, Prog.eval]
    exact ih _

/-- Every level-1 question on the lifted path had its implementation run on the flattened path. -/
theorem path_flatten (impl : Impl P₀ P₁) (σ : Strategy P₀) (p : Prog P₁ R) :
    ∀ q ∈ p.path (lift impl σ), (impl q).path σ ⊆ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q hq; cases hq
  | ask q₀ k ih =>
    intro q hq
    simp only [Prog.path, List.mem_cons] at hq
    simp only [flatten, Prog.path_bind]
    rcases hq with rfl | hq
    · exact List.subset_append_left _ _
    · intro x hx
      exact List.mem_append_right _ (ih _ q hq hx)

/-- **Composition theorem.** A sound level-1 program, run through a sound implementation of its
questions over level 0, is a sound level-0 program. So soundness, and the `unknown` shape above,
compose up any number of levels, and the cited questions of the composed run are level-0
questions asked by the composed run itself. -/
theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  constructor
  · intro σ hσ hneg
    rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl σ) hneg
  · intro σ hσ hadm
    rw [eval_flatten]
    refine hp.2 _ (lift_checked impl σ) ?_
    intro q hq hnone
    have hsub := path_flatten impl σ p q hq
    have hadm' : AdmissibleOn σ ((impl q).path σ) := fun x hx => hadm x (hsub hx)
    exact hi q σ hσ hadm' hnone

end Arch

#print axioms Arch.flatten_sound
#print axioms Arch.run_sound_of_cited
#print axioms Arch.run_pos
