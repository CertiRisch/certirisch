import Risch.Spec.Answer

/-!
# The integrator's specification layer (S0): Complete

D9: completeness in the correct-answer form and the `unknown`-iff (`Correct`, `DecisiveOn`, `OkComplete`, `unknown_iff`); D5′: completeness through composition (`ImplExact`, `flatten_complete`, `ImplDecides`, `no_passthrough`), and S20's relativized form `no_passthrough_on` (added at
S1's M4, ADR 0036 §14.9).

ADR 0034 (signed off by the lead 2026-11-16, draft v2.2), Appendix A, moved verbatim into the
library at S1's M0 (ADR 0036 §8); only the linter cleanup changes the proofs' text.
-/

namespace Risch.S0

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

/-! ## D9: completeness in the correct-answer form, and the `unknown`-iff (review H1) -/

/-- **D9a.** A strategy whose every answer is TRUE (semantic; not necessarily checkable). -/
def Correct (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.Ok q a

theorem checked_correct {σ : Strategy P} (h : Checked σ) : Correct σ :=
  fun q a hs => P.chk_sound q a (h q a hs)

/-- **D9b.** Answers every question on the program's own path (path-local; review H1). -/
def DecisiveOn (σ : Strategy P) (p : Prog P R) : Prop := ∀ q ∈ p.path σ, σ q ≠ none

/-- **D9c.** Completeness: under every correct strategy decisive on its path, `pos` iff the goal. -/
def CompleteProg {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)

/-- **D9d.** Every question has a true answer (semantic completeness of the answer type: excluded
middle for yes/no classes, finite-dimensionality for basis classes). The hypothesis of S9. -/
def OkComplete (P : Problems) : Prop := ∀ q, ∃ a, P.Ok q a

/-- **S9 (non-vacuity).** With `OkComplete`, a correct strategy answering every question and
agreeing with every checked answer of the run exists. -/
theorem exists_decisive_correct (hok : OkComplete P) (O : Oracle P) :
    ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      ∀ q, stratOf O q ≠ none → τ q = stratOf O q := by
  classical
  refine ⟨fun q => match stratOf O q with
    | some a => some a
    | none => some (Classical.choose (hok q)), ?_, ?_, ?_⟩
  · intro q a h
    cases hs : stratOf O q with
    | none => simp only [hs] at h; cases h; exact Classical.choose_spec (hok q)
    | some b => simp only [hs] at h; cases h; exact P.chk_sound q _ (stratOf_checked O q _ hs)
  · intro q; cases hs : stratOf O q <;> simp [hs]
  · intro q hq
    cases hs : stratOf O q with
    | none => exact absurd hs hq
    | some b => simp [hs]

/-- **S8 (the generic `unknown`-iff, both forms; review H1, M6).** For a complete program over an
`OkComplete` class: the goal holds iff the program answers `pos` under EVERY correct strategy
decisive on its path (first form, the ∀-choice form of rule 9c (a′)), iff it does under SOME correct,
everywhere-decisive strategy that agrees with the run's checked answers ("the same run with the cited
questions answered truthfully"; second form). The first form's ← needs S9 (v1's sketch missed it). -/
theorem unknown_iff {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (hc : CompleteProg Goal p) (hok : OkComplete P) (O : Oracle P) :
    (Goal ↔ ∀ τ : Strategy P, Correct τ → DecisiveOn τ p → ∃ c, p.eval τ = .pos c) ∧
    (Goal ↔ ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      (∀ q, stratOf O q ≠ none → τ q = stratOf O q) ∧ ∃ c, p.eval τ = .pos c) := by
  obtain ⟨τ₀, hc₀, hd₀, hag₀⟩ := exists_decisive_correct hok O
  have hd₀' : DecisiveOn τ₀ p := fun q _ => hd₀ q
  refine ⟨⟨fun hg τ hτ hd => (hc τ hτ hd).1 hg, fun h => (hc τ₀ hc₀ hd₀').2 (h τ₀ hc₀ hd₀')⟩,
    ⟨fun hg => ⟨τ₀, hc₀, hd₀, hag₀, (hc τ₀ hc₀ hd₀').1 hg⟩, ?_⟩⟩
  rintro ⟨τ, hτ, hd, -, hpos⟩
  exact (hc τ hτ (fun q _ => hd q)).2 hpos

/-! ## D5′: completeness through composition (review M3) -/

/-- **D5′.** An implementation is exact when, under every CORRECT lower strategy admissible on its
path, an explicit `no` is true. With pass-through, `open` and rejected answers need nothing: they
are asked as level-1 questions, which a correct strategy answers (or leaves to a true `Pess`). So an
implementation that never claims `no` is exact, and an internal class may check by recomputation
without losing completeness (a correct answer it rejects is passed through). -/
def ImplExact (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Correct σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

theorem ImplExact.toSound {impl : Impl P₀ P₁} (h : ImplExact impl) : ImplSound impl :=
  fun q σ hσ hadm hn => h q σ (checked_correct hσ) hadm hn

/-- Completeness under exact strategies (correct answers; missing answers truthful). -/
def CompleteProgE {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → AdmissibleOn σ (p.path σ) → (Goal ↔ ∃ c, p.eval σ = .pos c)

theorem completeE_toComplete {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (h : CompleteProgE Goal p) : CompleteProg Goal p :=
  fun σ hσ hd => h σ hσ (fun q hq hn => absurd hn (hd q hq))

theorem lift_correct (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Correct σ) :
    Correct (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact P₁.chk_sound q _ hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **S18 (`flatten_complete`).** Completeness composes through an exact implementation. -/
theorem flatten_complete {Cert W : Type} {Goal : Prop} {p : Prog P₁ (Res Cert W)}
    (hp : CompleteProgE Goal p) {impl : Impl P₀ P₁} (hi : ImplExact impl) :
    CompleteProgE Goal (flatten impl p) := by
  intro σ hσ hadm
  rw [eval_flatten]
  refine hp _ (lift_correct impl hσ) ?_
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


/-- **D5″ (review of v2.1, H2).** An implementation DECIDES when, with the level below answered on
its path, it returns a checked answer or an explicit `no`. Without it, a do-nothing implementation
(always `open`) is `ImplExact` and its composition "complete" (S18), yet every run cites the level-1
question itself. Per-stage obligation beside `ImplExact` for any completeness, iff or never-`unknown`
claim. -/
def ImplDecides (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.chk q a = true) ∨ (impl q).eval σ = .no

/-- **S20 (`no_passthrough`; the reviewer's proof).** Under `ImplDecides`, if every level-0 question
on the composed path is answered, no level-1 question is passed through. Equivalently, an `unknown`
citing an internal question also cites an unanswered lower question. -/
theorem no_passthrough {impl : Impl P₀ P₁} (hd : ImplDecides impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hall : ∀ x, Sum.inl x ∈ (flatten impl p).path σ → σ (.inl x) ≠ none) :
    ∀ q, Sum.inr q ∉ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q h; cases h
  | ask q₀ k ih =>
    intro q hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL] at hq
    have hdec : DecisiveOn σ.left (impl q₀) := by
      intro x hx
      apply hall x
      rw [flatten_ask, Prog.path_bind, path_mapL]
      exact List.mem_append_left _ (List.mem_map_of_mem hx)
    have hσl : Checked σ.left := fun x b hb => hσ (.inl x) b hb
    rcases hd q₀ σ.left hσl hdec with ⟨a, ha, hc⟩ | hno
    · rw [ha] at hq
      simp only [cont, hc, ↓reduceIte] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih (some a) (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, ha]
        simp only [cont, hc, ↓reduceIte]
        exact List.mem_append_right _ hx
    · rw [hno] at hq
      simp only [cont] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih none (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, hno]
        simp only [cont]
        exact List.mem_append_right _ hx

/-- `ImplDecides` restricted to the questions satisfying `G`. -/
def ImplDecidesOn (G : P₁.Q → Prop) (impl : Impl P₀ P₁) : Prop :=
  ∀ q, G q → ∀ (σ : Strategy P₀), Checked σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.chk q a = true) ∨ (impl q).eval σ = .no

/-- **S20 relativized (`no_passthrough_on`; ADR 0036 amendment C re-check L2, the reviewer's
proof; added at S1's M4 beside S20, which is unchanged)**: it suffices that the level-1 program asks only `G`-questions under the
lifted strategy (what `step_qlog` supplies, `lift_checked`). -/
theorem no_passthrough_on (G : P₁.Q → Prop) {impl : Impl P₀ P₁} (hd : ImplDecidesOn G impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hG : ∀ q ∈ p.path (lift impl σ), G q)
    (hall : ∀ x, Sum.inl x ∈ (flatten impl p).path σ → σ (.inl x) ≠ none) :
    ∀ q, Sum.inr q ∉ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q h; cases h
  | ask q₀ k ih =>
    intro q hq
    have hG0 : G q₀ := hG q₀ (by simp [Prog.path])
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL] at hq
    have hdec : DecisiveOn σ.left (impl q₀) := by
      intro x hx
      apply hall x
      rw [flatten_ask, Prog.path_bind, path_mapL]
      exact List.mem_append_left _ (List.mem_map_of_mem hx)
    have hσl : Checked σ.left := fun x b hb => hσ (.inl x) b hb
    rcases hd q₀ hG0 σ.left hσl hdec with ⟨a, ha, hc⟩ | hno
    · rw [ha] at hq
      simp only [cont, hc, ↓reduceIte] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih (some a) (fun x hx => hG x ?_) (fun x hx => hall x ?_) q h
        · have hl : lift impl σ q₀ = some a := by simp [lift, ha, hc]
          simp [Prog.path, hl, hx]
        · rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, ha]
          simp only [cont, hc, ↓reduceIte]
          exact List.mem_append_right _ hx
    · rw [hno] at hq
      simp only [cont] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih none (fun x hx => hG x ?_) (fun x hx => hall x ?_) q h
        · have hl : lift impl σ q₀ = none := by simp [lift, hno]
          simp [Prog.path, hl, hx]
        · rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, hno]
          simp only [cont]
          exact List.mem_append_right _ hx

end Risch.S0
