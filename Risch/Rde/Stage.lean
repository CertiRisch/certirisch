import Risch.Lint.DroppedHyp
/-!
# Stage forms for the Risch differential equation (ADR 0005, P8; signed off 2026-11-02)

Every stage of the RDE pipeline takes witnesses and returns an `Outcome`: a computed next
problem, "no solution", or `reject` (a witness that failed its checks, i.e. a producer bug). Its
lemma holds **for every witness**. The lemma takes one of two forms:

* `Outcome.Sound`, for **exact** stages: `next` preserves solvability (`⇔`).
* `Outcome.SoundBounded`, for **bounded** stages. `S`/`S'` are the bounded problems and
  `Sinf`/`S'inf` the unbounded ones. Then `next` gives `S p → S' p′` (what a "no" needs) and
  `S'inf p′ → Sinf p` (recovery of an unbounded solution).

Recovery takes the **unbounded** next problem, so it composes along chains
(`Outcome.SoundBounded.bind`). A bounded `⇔` would be false: review 2 of P8, forgery S2.
-/

namespace Risch.Rde

universe u v w

/-- The outcome of a stage. -/
inductive Outcome (P : Type u) where
  | next (p : P)
  | no
  | reject

namespace Outcome

variable {P : Type u} {P' : Type v} {P'' : Type w}

/-- Run the next stage on a `next` outcome. -/
def bind (o : Outcome P') (f : P' → Outcome P'') : Outcome P'' :=
  match o with
  | .next p' => f p'
  | .no => .no
  | .reject => .reject

/-- **Exact stages.** -/
def Sound (S : P → Prop) (S' : P' → Prop) (p : P) : Outcome P' → Prop
  | .next p' => (S p ↔ S' p')
  | .no => ¬ S p
  | .reject => True

/-- **Bounded stages** (signed off with the unbounded recovery clause). -/
def SoundBounded (S Sinf : P → Prop) (S' S'inf : P' → Prop) (p : P) : Outcome P' → Prop
  | .next p' => (S p → S' p') ∧ (S'inf p' → Sinf p)
  | .no => ¬ S p
  | .reject => True

/-- An exact stage is a bounded one with no bound (`S = Sinf`, `S' = S'inf`). -/
theorem Sound.toBounded {S : P → Prop} {S' : P' → Prop} {p : P} {o : Outcome P'}
    (h : Sound S S' p o) : SoundBounded S S S' S' p o := by
  cases o with
  | next p' => exact ⟨h.mp, h.mpr⟩
  | no => exact h
  | reject => trivial

/-- **Composition.** A sound stage followed by a stage that is sound on every next problem is
sound. This covers exact then bounded, and bounded then bounded. -/
theorem SoundBounded.bind {S Sinf : P → Prop} {S' S'inf : P' → Prop} {S'' S''inf : P'' → Prop}
    {p : P} {o : Outcome P'} {f : P' → Outcome P''} (h₁ : SoundBounded S Sinf S' S'inf p o)
    (h₂ : ∀ p', SoundBounded S' S'inf S'' S''inf p' (f p')) :
    SoundBounded S Sinf S'' S''inf p (o.bind f) := by
  cases o with
  | no => exact h₁
  | reject => trivial
  | next p' =>
    have h2 := h₂ p'
    change SoundBounded S Sinf S'' S''inf p (f p')
    cases hf : f p' with
    | no => rw [hf] at h2; exact fun hS => h2 (h₁.1 hS)
    | reject => trivial
    | next p'' =>
      rw [hf] at h2
      exact ⟨fun hS => h2.1 (h₁.1 hS), fun hinf => h₁.2 (h2.2 hinf)⟩

/-- An exact stage followed by a bounded one. -/
theorem Sound.bind {S : P → Prop} {S' S'inf : P' → Prop} {S'' S''inf : P'' → Prop}
    {p : P} {o : Outcome P'} {f : P' → Outcome P''} (h₁ : Sound S S' p o)
    (hS' : ∀ p', S'inf p' → S' p')
    (h₂ : ∀ p', SoundBounded S' S'inf S'' S''inf p' (f p')) :
    SoundBounded S S S'' S''inf p (o.bind f) := by
  refine SoundBounded.bind (S' := S') (S'inf := S') ?_ (fun p' => ?_)
  · exact h₁.toBounded
  · have h2 := h₂ p'
    cases hf : f p' with
    | no => rw [hf] at h2; exact h2
    | reject => trivial
    | next p'' => rw [hf] at h2; exact ⟨h2.1, fun h => hS' p' (h2.2 h)⟩

/-- What a chain proves at the end: **"no" refutes the first problem**. -/
theorem SoundBounded.no_imp {S Sinf : P → Prop} {S' S'inf : P' → Prop} {p : P}
    (h : SoundBounded S Sinf S' S'inf p .no) : ¬ S p := h

/-- ... and a solution of the last problem, of any degree, **recovers one of the first**. -/
theorem SoundBounded.recover {S Sinf : P → Prop} {S' S'inf : P' → Prop} {p : P} {p' : P'}
    (h : SoundBounded S Sinf S' S'inf p (.next p')) (h' : S'inf p') : Sinf p := h.2 h'

end Outcome

end Risch.Rde
