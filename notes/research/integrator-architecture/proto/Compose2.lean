/-
Architecture spike prototype P1 v2 (scratch only; not for the library). Supersedes Compose.lean,
following the architecture review (~/scratch/review-arch/REPORT.md):

* H2: every answer is checked, on both sides. A question class has a *Spec-typed* answer `A q`
  (a yes-certificate, a no-certificate, a basis with its completeness claim, a three-valued
  verdict, ...), a checker `chk`, and a meaning `Ok q a` that the checker implies. A missing answer
  makes the program continue under the class's *pessimistic assumption* `Pess q` (for a yes/no
  question, `¬ Holds q`). `cited` = the questions on the path with no checked answer. No oracle is
  trusted: `OracleSound` is gone from the headline.
* H3: a lemma that `cited` is a function of the program (computed from `f`) and the *checked*
  answers only, and an invariance lemma: if checked answers are canonical (unique), `cited` does
  not depend on which oracle produced them, only on which questions were answered.
* L2: `cited` is computable.
* L4: iterated composition (`implSound_comp`).
-/
import Mathlib.Data.List.Basic

namespace Arch2

/-- A question class with Spec-typed, checked answers. -/
structure Problems where
  Q : Type
  /-- The answer type: may carry a yes-certificate, a no-certificate, a basis, … -/
  A : Q → Type
  /-- What a (checked) answer claims, e.g. "the basis spans all solutions", "f is not elementary". -/
  Ok : (q : Q) → A q → Prop
  chk : (q : Q) → A q → Bool
  chk_sound : ∀ q a, chk q a = true → Ok q a
  /-- The assumption a program continues under when no checked answer is available. -/
  Pess : Q → Prop

inductive Prog (P : Problems) (R : Type) where
  | ret : R → Prog P R
  | ask : (q : P.Q) → (Option (P.A q) → Prog P R) → Prog P R

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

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
/-- Two strategies that agree on the path give the same path and result. -/
theorem eval_path_congr (σ τ : Strategy P) (p : Prog P R) (h : ∀ q ∈ p.path σ, σ q = τ q) :
    p.eval σ = p.eval τ ∧ p.path σ = p.path τ := by
  induction p with
  | ret r => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    have hq : σ q = τ q := h q (List.mem_cons_self ..)
    have := ih (σ q) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [eval, path, hq] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩
end Prog

def Checked (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.chk q a = true
def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → P.Pess q

structure Spec (R : Type) where
  isNeg : R → Prop
  Ok : R → Prop

/-- Positive results rest on checked answers only; negative results also on the pessimistic
assumptions taken on the path. -/
def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

/-! ### The driver: an untrusted oracle, re-checked -/

/-- An oracle proposes an answer or nothing; nothing it says is trusted. -/
abbrev Oracle (P : Problems) := (q : P.Q) → Option (P.A q)

def stratOf (O : Oracle P) : Strategy P := fun q =>
  match O q with
  | some a => if P.chk q a then some a else none
  | none => none

theorem stratOf_checked (O : Oracle P) : Checked (stratOf O) := by
  intro q a h
  unfold stratOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Cited questions: on the path, with no checked answer. Computable (review L2). -/
def cited (O : Oracle P) (p : Prog P R) : List P.Q :=
  (p.path (stratOf O)).filter (fun q => (stratOf O q).isNone)

theorem mem_cited {O : Oracle P} {p : Prog P R} {q : P.Q} :
    q ∈ cited O p ↔ q ∈ p.path (stratOf O) ∧ stratOf O q = none := by
  simp [cited, Option.isNone_iff_eq_none]

/-- Positive answers hold, whatever the oracle. -/
theorem run_pos {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hneg : ¬ sp.isNeg (p.eval (stratOf O))) : sp.Ok (p.eval (stratOf O)) :=
  hp.1 _ (stratOf_checked O) hneg

/-- **The `unknown` meaning, with no trusted oracle** (review H2): if the pessimistic assumption
holds for every cited question, the run's result holds. With no cited question, this is plain
soundness: every negative answer then rests on checked no-certificates. -/
theorem run_sound_of_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hc : ∀ q ∈ cited O p, P.Pess q) : sp.Ok (p.eval (stratOf O)) :=
  hp.2 _ (stratOf_checked O) (fun q hq hn => hc q (mem_cited.2 ⟨hq, hn⟩))

theorem run_sound_of_no_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (h : cited O p = []) : sp.Ok (p.eval (stratOf O)) :=
  run_sound_of_cited hp O (by simp [h])

/-! ### H3: what `cited` depends on -/

/-- `cited` is a function of the program (computed from `f`) and of the *checked* answers on its
path: two oracles whose checked answers agree there cite the same questions. This is all rule 9c
gets without canonical witnesses: the cited questions may depend on which checked witness an
oracle chose (option (b), for sign-off). -/
theorem cited_congr (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q ∈ p.path (stratOf O), stratOf O q = stratOf O' q) : cited O p = cited O' p := by
  have := Prog.eval_path_congr _ _ p h
  unfold cited
  rw [← this.2]
  exact List.filter_congr (fun q hq => by rw [h q hq])

/-- Checked answers are canonical when the checker accepts at most one answer per question
(e.g. a reduced row-echelon basis, a normalized log part). -/
def Canonical (P : Problems) : Prop := ∀ q (a b : P.A q), P.chk q a = true → P.chk q b = true → a = b

/-- **Invariance (option (a))**: with canonical answers, `cited` depends only on the program and on
*which* questions each oracle answers, not on how. Rule 9c's "computed from `f`" then holds up to
the oracle's power, which is inherent (a stronger oracle answers more). -/
theorem cited_invariant (hcan : Canonical P) (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q, (stratOf O q).isSome = (stratOf O' q).isSome) : cited O p = cited O' p := by
  apply cited_congr
  intro q _
  have h1 := stratOf_checked O q
  have h2 := stratOf_checked O' q
  cases hs : stratOf O q with
  | none =>
    cases hs' : stratOf O' q with
    | none => rfl
    | some b => have := h q; rw [hs, hs'] at this; cases this
  | some a =>
    cases hs' : stratOf O' q with
    | none => have := h q; rw [hs, hs'] at this; cases this
    | some b => rw [hcan q a b (h1 a hs) (h2 b hs')]

/-! ### Composition -/

def recheck (q : P₁.Q) : Option (P₁.A q) → Option (P₁.A q)
  | some a => if P₁.chk q a then some a else none
  | none => none

/-- An implementation of level 1's questions by programs over level 0, returning Spec-typed
answers (bases, three-valued verdicts, …). -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (Option (P₁.A q))

/-- Its contract (stated after re-checking, review L3): if no checked level-1 answer comes out,
level 1's pessimistic assumption holds, given level 0's on the path. -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    recheck q ((impl q).eval σ) = none → P₁.Pess q

def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog P₀ R
  | .ret r => .ret r
  | .ask q k => (impl q).bind (fun o => flatten impl (k (recheck q o)))

def lift (impl : Impl P₀ P₁) (σ : Strategy P₀) : Strategy P₁ :=
  fun q => recheck q ((impl q).eval σ)

theorem lift_checked (impl : Impl P₀ P₁) (σ : Strategy P₀) : Checked (lift impl σ) := by
  intro q a h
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

/-- Admissibility lifts through a sound implementation. -/
theorem admissible_lift {impl : Impl P₀ P₁} (hi : ImplSound impl) (σ : Strategy P₀)
    (hσ : Checked σ) (p : Prog P₁ R) (hadm : AdmissibleOn σ ((flatten impl p).path σ)) :
    AdmissibleOn (lift impl σ) (p.path (lift impl σ)) := by
  intro q hq hnone
  exact hi q σ hσ (fun x hx => hadm x (path_flatten impl σ p q hq hx)) hnone

theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl σ) hneg
  · rw [eval_flatten]
    exact hp.2 _ (lift_checked impl σ) (admissible_lift hi σ hσ p hadm)

/-- **Iterated composition** (review L4): implementations compose. -/
theorem implSound_comp {i01 : Impl P₀ P₁} {i12 : Impl P₁ P₂} (h01 : ImplSound i01)
    (h12 : ImplSound i12) : ImplSound (fun q => flatten i01 (i12 q)) := by
  intro q σ hσ hadm hnone
  rw [eval_flatten] at hnone
  exact h12 q (lift i01 σ) (lift_checked i01 σ) (admissible_lift h01 σ hσ (i12 q) hadm) hnone

/-! ### Negative controls (rule 9) -/

/-- A two-question toy class: is `n` even? Answers are `Bool` verdicts checked by computation. -/
def Even : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun n b => (b = true ↔ n % 2 = 0)
  chk := fun n b => b == (n % 2 == 0)
  chk_sound := by intro n b h; simp at h; subst h; simp
  Pess := fun n => n % 2 ≠ 0

/-- A lying oracle is harmless: its wrong verdict fails the checker, so the question is cited. -/
example : cited (P := Even) (fun _ => some false) (Prog.ask ((4 : ℕ) : Even.Q) (fun _ => Prog.ret ()))
    = [((4 : ℕ) : Even.Q)] := by
  rfl

/-- An honest oracle: nothing cited. -/
example : cited (P := Even) (fun (n : ℕ) => some (n % 2 == 0)) (Prog.ask ((4 : ℕ) : Even.Q) (fun _ => Prog.ret ()))
    = [] := by
  rfl

end Arch2

#print axioms Arch2.flatten_sound
#print axioms Arch2.implSound_comp
#print axioms Arch2.run_sound_of_cited
#print axioms Arch2.cited_invariant
