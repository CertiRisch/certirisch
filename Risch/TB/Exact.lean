import Risch.TB.Support
import Risch.TB.Real

/-!
# ADR 0055 stage 2b-i: the exact specialization of a pass, and TB-S6's `undefined` clause

* Run level: an `undefined` refusal of `buildFQ` comes from one pass (`bpass` from the empty state)
  at choices `loopA` reached, whose shifts are empty; off `sfIn` (option (A), the lead 2026-11-28)
  the refusing state has no witness generator.
-/

namespace Risch.TB.Ex

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

set_option linter.unusedSectionVars false

section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- `loopA` never sets shifts. -/
theorem loopStep_shift {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K}
    (h : loopStep cf sub sub0 rn tw = .inr (rn', tw', b)) : rn'.shift = rn.shift := by
  unfold loopStep at h
  dsimp only at h
  split at h
  all_goals first | (simp at h; done) | skip
  all_goals
    split_ifs at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl

theorem reached_shift {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : rn.shift = [] := by
  induction hr with
  | init => rfl
  | step _ hstep ih => rw [loopStep_shift hstep, ih]

/-- A refusal `loopA` returns, other than `outOfScope`, is a pass's refusal at reached choices. -/
theorem loopA_fail {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b0 : BSt K₀ K), Reached cf sub sub0 rn →
      ∀ (w : RefuseC) (b : BSt K₀ K), (∀ m, w ≠ .outOfScope m) →
      (loopA cf sub sub0 f rn tw b0).1 = .fail w b →
      ∃ rn', Reached cf sub sub0 rn' ∧ bpass cf rn' sub sub0 [] [] (some []) = .fail w b
  | 0, rn, tw, b0, _, w, b, hw, h => by
    simp only [loopA, BR.fail.injEq] at h
    exact absurd h.1.symm (hw _)
  | f + 1, rn, tw, b0, hr, w, b, hw, h => by
    rw [loopA] at h
    cases hs : loopStep cf sub sub0 rn tw with
    | inl r =>
      rw [hs] at h
      obtain ⟨r0, rn1, tw1⟩ := r
      simp only at h
      subst h
      refine ⟨rn, hr, ?_⟩
      unfold loopStep at hs
      dsimp only at hs
      split at hs
      all_goals first
        | (split_ifs at hs <;> simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
            BR.fail.injEq] at hs <;> obtain ⟨⟨rfl, -⟩, -, -⟩ := hs <;> exact absurd rfl (hw _))
        | (simp only [Sum.inl.injEq, Prod.mk.injEq] at hs; obtain ⟨h1, -, -⟩ := hs
           first | exact h1 | (subst h1; assumption) | (rw [← h1]; assumption))
    | inr x =>
      rw [hs] at h
      obtain ⟨rn', tw', b2⟩ := x
      exact loopA_fail f rn' tw' b2 (.step hr hs) w b hw h

theorem pickC_ne_undefined (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    ∀ (cs : List (RepCertC K₀ K)) (i : ℕ) (m : Option String),
      (pickC cf e₀ cs i m).1 ≠ .error .undefined
  | [], i, m => by simp [pickC]
  | c :: cs, i, m => by
    unfold pickC
    split
    · simp
    · exact pickC_ne_undefined cf e₀ cs _ _

/-- **An `undefined` refusal of the builder** is a pass's `undefined` at reached choices (so with no
shifts); off `sfIn`, its state has no witness generator (option (A)). -/
theorem buildC_undefined {cf : BCfg K₀ K} {e₀ : ExprK K₀} (h : buildC cf e₀ = .error .undefined) :
    ∃ rn b, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn ∧ rn.shift = [] ∧
      bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) = .fail .undefined b ∧
      (sfIn e₀ = true ∨
        b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) = false) := by
  unfold buildC buildCT at h
  dsimp only at h
  split at h
  · rename_i w b _ _ hla
    simp only [Except.error.injEq] at h
    split_ifs at h with hw
    all_goals try (cases h; done)
    · subst h
      obtain ⟨rn', hr, hp⟩ := loopA_fail _ _ _ _ .init RefuseC.undefined b (by intro m h'; cases h') (by rw [hla])
      refine ⟨rn', b, hr, reached_shift hr, hp, ?_⟩
      by_cases hs : sfIn e₀ = true
      · exact .inl hs
      · right
        simp only [Bool.not_eq_true] at hs
        by_contra hg
        simp only [Bool.not_eq_false] at hg
        exact hw ⟨.inr ⟨rfl, hg⟩, hs⟩
  all_goals
    repeat' (split at h)
    all_goals first | exact (pickC_ne_undefined _ _ _ _ _ h).elim | simp at h

end Run

end Risch.TB.Ex
