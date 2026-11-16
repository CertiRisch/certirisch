import Risch.Spec.Compose

/-!
# The integrator's specification layer (S0): Answer

D12: classes checked by recomputation; D8: reports, answers and their meaning (`report`, `Answer.Holds`, `report_sound`); D13: faithful pessimistic assumptions.

ADR 0034 (signed off by the lead 2026-11-16, draft v2.2), Appendix A, moved verbatim into the
library at S1's M0 (ADR 0036 §8); only the linter cleanup changes the proofs' text.
-/

namespace Risch.S0

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

/-! ## D12: classes checked by recomputation (the S1 template; review H3) -/

/-- **D12.** A class whose checker recomputes a verified procedure `f` (positives AND negatives):
it accepts exactly `f q`. `hf` is the procedure's correctness. -/
def recomputeClass (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Problems where
  Q := Q
  A := A
  Ok := Ok
  chk := fun q a => decide (a = f q)
  chk_sound := by intro q a h; rw [of_decide_eq_true h]; exact hf q
  Pess := Pess

/-- **S16.** Recomputation classes are canonical (rule 9c (a) holds for them). -/
theorem recomputeClass_canonical (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Canonical (recomputeClass Q A f Ok hf Pess) := by
  intro q a b ha hb
  simp only [recomputeClass, decide_eq_true_eq] at ha hb
  rw [ha, hb]

/-! ## D8: reports, answers and their meaning -/

/-- **D8a.** What a level's program returns: a certificate, an invalid-tower witness, or a negative
verdict. -/
inductive Res (Cert W : Type) where
  | pos (c : Cert)
  | invalid (w : W)
  | neg
  deriving DecidableEq

/-- **D8b.** The answer type of every level. `refused` is produced by front ends (a presentation
outside a class, a failed parse), never by `report`. -/
inductive Answer (Cert W Q Ref : Type) where
  | integral (c : Cert)
  | notElementary
  | invalidTower (w : W)
  | unknown (qs : List Q)
  | refused (r : Ref)
  deriving DecidableEq

/-- **D8c.** What a result claims, from the level's meanings: `IntHolds c` (F3: the certificate's
identity in the realization), `NotElem` (no elementary integral, any constants), and
`Invalid w` (review H2): the relation witness's **data-level** claim (as v1's
`rischV_invalidTower_iff`: the tower is not regular), stated without any realization. Irregular
towers CAN have realizations over an algebraically closed `C` (Appendix B's `irregular_real`). -/
def resSpec {Cert W : Type} (IntHolds : Cert → Prop) (NotElem : Prop) (Invalid : W → Prop) :
    Spec (Res Cert W) where
  isNeg := fun r => match r with | .neg => True | _ => False
  Ok := fun r => match r with
    | .pos c => IntHolds c
    | .invalid w => Invalid w
    | .neg => NotElem

/-- **D8d.** The report of a run: a negative verdict with cited questions is `unknown`. -/
def report {Cert W Ref : Type} (O : Oracle P) (p : Prog P (Res Cert W)) : Answer Cert W P.Q Ref :=
  match p.eval (stratOf O) with
  | .pos c => .integral c
  | .invalid w => .invalidTower w
  | .neg => if (cited O p).isEmpty then .notElementary else .unknown (cited O p)

/-- **D8e.** The meaning of an answer (`IntHolds`/`NotElem` in one realization; `Invalid` and
`Pess` realization-independent; `refused` claims nothing). -/
def Answer.Holds {Cert W Q Ref : Type} (IntHolds : Cert → Prop) (NotElem : Prop)
    (Invalid : W → Prop) (Pess : Q → Prop) : Answer Cert W Q Ref → Prop
  | .integral c => IntHolds c
  | .notElementary => NotElem
  | .invalidTower w => Invalid w
  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem
  | .refused _ => True

/-- **S7 (report soundness).** -/
theorem report_sound {Cert W Ref : Type} {IntHolds : Cert → Prop} {NotElem : Prop}
    {Invalid : W → Prop} {p : Prog P (Res Cert W)}
    (hp : SoundProg (resSpec IntHolds NotElem Invalid) p) (O : Oracle P) :
    (report (Ref := Ref) O p).Holds IntHolds NotElem Invalid P.Pess := by
  unfold report
  cases hr : p.eval (stratOf O) with
  | pos c =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | invalid w =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | neg =>
    by_cases he : (cited O p).isEmpty
    · simp only [he, ite_true, Answer.Holds]
      have := run_sound_of_cited hp O (by
        intro q hq; simp [List.isEmpty_iff.mp he] at hq)
      rw [hr] at this; exact this
    · simp only [he, Bool.false_eq_true, ite_false, Answer.Holds]
      intro hc
      have := run_sound_of_cited hp O hc
      rw [hr] at this; exact this

/-! ## D13: faithful pessimistic assumptions (review M7) -/

/-- **D13.** A yes/no class's pessimistic assumption is faithful when it is exactly "the question
has no positive answer" for a stated meaning `Holds`. Every stage ADR proves it per class, with a
question where `Pess` holds and one where it fails (Appendix B does so for the toy classes). -/
def PessFaithful (P : Problems) (Holds : P.Q → Prop) : Prop := ∀ q, P.Pess q ↔ ¬ Holds q

/-- **S17.** With faithful `Pess`, an `unknown`'s premise is exactly "every cited question is false". -/
theorem unknown_premise_faithful {P : Problems} {Holds : P.Q → Prop} (h : PessFaithful P Holds)
    (qs : List P.Q) : (∀ q ∈ qs, P.Pess q) ↔ ∀ q ∈ qs, ¬ Holds q :=
  ⟨fun hq q hm => (h q).1 (hq q hm), fun hq q hm => (h q).2 (hq q hm)⟩

end Risch.S0
