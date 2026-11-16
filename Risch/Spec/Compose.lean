import Risch.Spec.Oracle

/-!
# The integrator's specification layer (S0): Compose

D5: composition with pass-through citation (`IOut`, `Impl`, `Problems.plus`, `flatten`, `lift`), `ImplSound`, `flatten_sound`, `implSound_comp`; D7: refinement (`Refines`, `refines_sound`).

ADR 0034 (signed off by the lead 2026-11-16, draft v2.2), Appendix A, moved verbatim into the
library at S1's M0 (ADR 0036 §8). The linter cleanup removed unused `first | … | …`
alternatives from `flatten_ask` and `cont_eval_path`; no statement changed.
-/

namespace Risch.S0

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

/-! ### Composition, with pass-through citation (lead, 2026-11-16; review M3's option) -/

/-- **D5a.** What an implementation of a level-1 question returns: a candidate answer (re-checked
by level 1's checker), an explicit `no` (justified only by `ImplSound`), or `open` (it cannot
decide). -/
inductive IOut (A : Type) where
  | ans (a : A)
  | no
  | open_

/-- An implementation of level 1's questions by programs over level 0. -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (IOut (P₁.A q))

/-- **D5b.** The composed class: level-0 questions (`inl`) and level-1 **pass-through** questions
(`inr`). A level-1 question is asked here when its implementation gives `open` or an answer that
fails level 1's checker; unanswered, it is cited. -/
abbrev Problems.plus (P₀ P₁ : Problems) : Problems where
  Q := P₀.Q ⊕ P₁.Q
  A := fun q => match q with | .inl q => P₀.A q | .inr q => P₁.A q
  Ok := fun q a => match q, a with | .inl q, a => P₀.Ok q a | .inr q, a => P₁.Ok q a
  chk := fun q a => match q, a with | .inl q, a => P₀.chk q a | .inr q, a => P₁.chk q a
  chk_sound := by
    intro q a h
    cases q with
    | inl q => exact P₀.chk_sound q a h
    | inr q => exact P₁.chk_sound q a h
  Pess := fun q => match q with | .inl q => P₀.Pess q | .inr q => P₁.Pess q

/-- A level-0 program, read over the composed class. -/
def Prog.mapL : Prog P₀ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => .ask (.inl q) (fun o => Prog.mapL (k o))

/-- The level-0 part of a composed strategy. -/
def Strategy.left (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₀ := fun q => σ (.inl q)

theorem eval_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).eval σ = p.eval σ.left := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ (.inl q))

theorem path_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).path σ = (p.path σ.left).map Sum.inl := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    exact congrArg (List.cons (Sum.inl q)) (ih _)

/-- **D5c.** Flatten a level-1 program: run each question's implementation over level 0; on
`open`, or on an answer level 1's checker rejects, ask the question itself (pass-through). -/
def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => (Prog.mapL (impl q)).bind fun o => match o with
    | .ans a => if P₁.chk q a then flatten impl (k (some a))
        else .ask (.inr q) (fun o' => flatten impl (k o'))
    | .no => flatten impl (k none)
    | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The level-1 strategy a composed strategy induces. -/
def lift (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₁ := fun q =>
  match (impl q).eval σ.left with
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

/-- The continuation `flatten` runs after an implementation's output. -/
def cont (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    IOut (P₁.A q) → Prog (Problems.plus P₀ P₁) R
  | .ans a => if P₁.chk q a then flatten impl (k (some a))
      else .ask (.inr q) (fun o' => flatten impl (k o'))
  | .no => flatten impl (k none)
  | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The lift's value from an implementation output. -/
def liftOut (q : P₁.Q) (σ : Strategy (Problems.plus P₀ P₁)) : IOut (P₁.A q) → Option (P₁.A q)
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

theorem flatten_ask (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    flatten impl (.ask q k) = (Prog.mapL (impl q)).bind (cont impl q k) := by
  simp only [flatten]
  rfl

theorem lift_eq (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q) :
    lift impl σ q = liftOut q σ ((impl q).eval σ.left) := by
  unfold lift liftOut; cases (impl q).eval σ.left <;> rfl

/-- The key step: the continuation's run is the run of `k` at the lifted answer, and its path
contains `k`'s flattened path (plus `inr q` when the output is passed through). -/
theorem cont_eval_path (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q)
    (k : Option (P₁.A q) → Prog P₁ R) (o : IOut (P₁.A q)) :
    (cont impl q k o).eval σ = (flatten impl (k (liftOut q σ o))).eval σ ∧
    (flatten impl (k (liftOut q σ o))).path σ ⊆ (cont impl q k o).path σ ∧
    ((∀ a, o = .ans a → P₁.chk q a = false) → o ≠ .no → Sum.inr q ∈ (cont impl q k o).path σ) := by
  cases o with
  | ans a =>
    by_cases h : P₁.chk q a = true
    · simp only [cont, liftOut, h, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · trivial
      · exact List.Subset.refl _
      · intro hr _; exact absurd (hr a rfl) (by simp [h])
    · simp only [cont, liftOut, h, Bool.false_eq_true, ↓reduceIte, Prog.path]
      refine ⟨?_, ?_, ?_⟩
      · rfl
      · exact List.subset_cons_self _ _
      · intro _ _; exact List.mem_cons_self ..
  | no =>
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · exact List.Subset.refl _
    · intro _ h; exact absurd rfl h
  | open_ =>
    simp only [cont, liftOut, Prog.path]
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · exact List.subset_cons_self _ _
    · intro _ _; exact List.mem_cons_self ..

theorem eval_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    (flatten impl p).eval σ = p.eval (lift impl σ) := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    rw [flatten_ask, Prog.eval_bind, eval_mapL, (cont_eval_path impl σ q k _).1]
    show _ = (k (lift impl σ q)).eval (lift impl σ)
    rw [lift_eq]
    exact ih _

/-- Every level-1 question on the lifted path had its implementation run (as `inl` questions) and,
when the lift is not a checked implementation answer, was itself asked (`inr q`). -/
theorem path_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    ∀ q ∈ p.path (lift impl σ),
      ((impl q).path σ.left).map Sum.inl ⊆ (flatten impl p).path σ ∧
      ((∀ a, (impl q).eval σ.left = .ans a → P₁.chk q a = false) →
        (impl q).eval σ.left ≠ .no → Sum.inr q ∈ (flatten impl p).path σ) := by
  induction p with
  | ret r => intro q hq; cases hq
  | ask q₀ k ih =>
    intro q hq
    have hq' : q = q₀ ∨ q ∈ (k (lift impl σ q₀)).path (lift impl σ) := by
      simpa [Prog.path] using hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL]
    obtain ⟨-, hsub, hin⟩ := cont_eval_path impl σ q₀ k ((impl q₀).eval σ.left)
    rcases hq' with rfl | hq'
    · exact ⟨List.subset_append_left _ _, fun hr hn => List.mem_append_right _ (hin
        (fun a ha => hr a ha) hn)⟩
    · rw [lift_eq] at hq'
      obtain ⟨h1, h2⟩ := ih _ q hq'
      exact ⟨fun x hx => List.mem_append_right _ (hsub (h1 hx)),
        fun hr hn => List.mem_append_right _ (hsub (h2 hr hn))⟩

theorem lift_checked (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) :
    Checked (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **D5d.** Soundness of an implementation: under a checked, admissible level-0 strategy, an
explicit `no` is true. (`open` needs no justification: it is passed through and cited.) -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

/-- Admissibility lifts through a sound implementation, with pass-through questions. -/
theorem admissible_lift {impl : Impl P₀ P₁} (hi : ImplSound impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hadm : AdmissibleOn σ ((flatten impl p).path σ)) :
    AdmissibleOn (lift impl σ) (p.path (lift impl σ)) := by
  intro q hq hnone
  obtain ⟨h1, h2⟩ := path_flatten impl σ p q hq
  unfold lift at hnone
  cases he : (impl q).eval σ.left with
  | ans a =>
    rw [he] at hnone
    by_cases hc : P₁.chk q a = true
    · simp [hc] at hnone
    · simp [hc] at hnone
      exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb; simpa using hc)
        (by rw [he]; exact nofun)) hnone
  | no =>
    refine hi q σ.left (fun x b hb => hσ (.inl x) b hb) (fun x hx hn => ?_) he
    exact hadm (.inl x) (h1 (List.mem_map_of_mem hx)) hn
  | open_ =>
    rw [he] at hnone
    exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb) (by rw [he]; exact nofun)) hnone

/-- **S3.** Soundness composes through a sound implementation (pass-through included). -/
theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl hσ) hneg
  · rw [eval_flatten]
    exact hp.2 _ (lift_checked impl hσ) (admissible_lift hi hσ p hadm)

/-- **S4.** Implementations compose (the composed one runs over `plus (plus …)`). -/
theorem implSound_comp {i01 : Impl P₀ P₁} {i12 : Impl P₁ P₂} (h01 : ImplSound i01)
    (h12 : ImplSound i12) : ImplSound (fun q => flatten i01 (i12 q)) := by
  intro q σ hσ hadm hno
  rw [eval_flatten] at hno
  exact h12 q (lift i01 σ) (lift_checked i01 hσ) (admissible_lift h01 hσ (i12 q) hadm) hno

/-! ## D7: refinement of a concrete run by its tree -/

/-- **D7.** A concrete run (a function of the answers it receives) refines a tree when, under every
checked strategy admissible on the tree's path, they agree. Each S1 provenance body proves this
(the pilots' `eval_eq`); it closes the gap between the spec and the library run (review §10). -/
def Refines (p : Prog P R) (run : Strategy P → R) : Prop :=
  ∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → p.eval σ = run σ

/-- **S15.** A refined run inherits the tree's soundness. -/
theorem refines_sound {sp : Spec R} {p : Prog P R} {run : Strategy P → R} (hr : Refines p run)
    (hp : SoundProg sp p) (σ : Strategy P) (hσ : Checked σ) (hadm : AdmissibleOn σ (p.path σ)) :
    sp.Ok (run σ) := by
  rw [← hr σ hσ hadm]; exact hp.2 σ hσ hadm

end Risch.S0
