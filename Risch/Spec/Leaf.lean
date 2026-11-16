import Risch.Spec.Complete

/-!
# The integrator's specification layer (S0): Leaf

D10: the leaf classes as one sum class, indexed by presentations (`Problems.sum`, `LeafFamily`, `Prog.inj`, `inj_sound`).

ADR 0034 (signed off by the lead 2026-11-16, draft v2.2), Appendix A, moved verbatim into the
library at S1's M0 (ADR 0036 §8); only the linter cleanup changes the proofs' text.
-/

namespace Risch.S0

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

/-! ## D10: the leaf classes as one sum class, indexed by presentations (review M2) -/

/-- **D10.** The sum of a family of question classes indexed by a `Type` of data (presentations:
level presentations are data in `Type`, while `Lev : Type 1`, so indexing by levels fails). -/
def Problems.sum {ι : Type} [DecidableEq ι] (Ps : ι → Problems) : Problems where
  Q := Σ i, (Ps i).Q
  A := fun q => (Ps q.1).A q.2
  Ok := fun q a => (Ps q.1).Ok q.2 a
  chk := fun q a => (Ps q.1).chk q.2 a
  chk_sound := fun q a h => (Ps q.1).chk_sound q.2 a h
  Pess := fun q => (Ps q.1).Pess q.2

/-- **D10b.** A leaf family: presentations `Idx` (data), their classes, and a rank (transcendence
degree of the presentation's level). The spec program is defined by recursion on rank: every O0
call (a constant extension, `k(α)`, or `k′` from O0r) asks into a presentation of rank STRICTLY
below the asking level's, so the recursion terminates (review M2). -/
structure LeafFamily where
  Idx : Type
  [decIdx : DecidableEq Idx]
  cls : Idx → Problems
  rank : Idx → ℕ

def Prog.inj {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) :
    Prog (Ps i) R → Prog (Problems.sum Ps) R
  | .ret r => .ret r
  | .ask q k => .ask ⟨i, q⟩ (fun o => Prog.inj i (k o))

/-- **S10.** Injection into the sum preserves soundness. -/
theorem inj_sound {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) {sp : Spec R}
    {p : Prog (Ps i) R} (hp : SoundProg sp p) : SoundProg sp (Prog.inj i p) := by
  have he : ∀ (σ : Strategy (Problems.sum Ps)) (p : Prog (Ps i) R),
      (Prog.inj i p).eval σ = p.eval (fun q => σ ⟨i, q⟩) ∧
      (Prog.inj i p).path σ = (p.path (fun q => σ ⟨i, q⟩)).map (fun q => ⟨i, q⟩) := by
    intro σ p
    induction p with
    | ret r => exact ⟨rfl, rfl⟩
    | ask q k ih =>
      obtain ⟨h1, h2⟩ := ih (σ ⟨i, q⟩)
      exact ⟨h1, by simp only [Prog.inj, Prog.path]; rw [h2]; rfl⟩
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [(he σ p).1] at hneg ⊢
    exact hp.1 _ (fun q a h => hσ _ _ h) hneg
  · rw [(he σ p).1]
    refine hp.2 _ (fun q a h => hσ _ _ h) (fun q hq hn => ?_)
    exact hadm ⟨i, q⟩ (by rw [(he σ p).2]; exact List.mem_map_of_mem hq) hn

end Risch.S0
