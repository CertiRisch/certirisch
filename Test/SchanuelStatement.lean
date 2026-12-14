import Risch.Transcendence.Schanuel

/-!
# `SchanuelConj` pinned (statement check; proposed, awaiting the lead's sign-off)

1. The body of `Risch.Transcendence.SchanuelConj` is pinned by `rfl` against a verbatim copy.
2. `schanuel` below is OpenAI's challenge statement (`openai/math` `0a7d702`,
   `lean/ComparatorChallenges/Schanuel.lean`), copied verbatim (`open scoped Real Complex`,
   `open IntermediateField`, `cexp`), proved from `SchanuelConj` by application alone: so
   `SchanuelConj` is at least as strong as their theorem. `schanuelConj_of` proves the converse, so
   the two are equivalent on our Mathlib.
3. Sanity tests (non-vacuity, CLAUDE.md "Definitions need human sign-off"): the `n = 0` instance
   holds; the statement with the linear-independence hypothesis dropped is false (`z = ![0]`); the
   statement with `n + 1` in place of `n` is false (`n = 0`). So neither the hypothesis nor the bound
   is idle.
`scripts/test_schanuel_statement.py` checks that perturbed copies fail to compile.
-/

open scoped Real Complex
open IntermediateField

namespace Risch.Test.SchanuelStatement

open Risch.Transcendence

/-- The pinned body. -/
example : SchanuelConj = ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl

/-- OpenAI's statement, verbatim (their docstring abbreviated), from `SchanuelConj`. -/
theorem schanuel (hS : SchanuelConj) (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) :=
  hS n z h

/-- The converse: their statement gives `SchanuelConj`. -/
theorem schanuelConj_of
    (h : ∀ (n : ℕ) (z : Fin n → ℂ) (_ : LinearIndependent ℚ z),
      n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))) :
    SchanuelConj :=
  h

private theorem trdeg_bot_eq_zero :
    Algebra.trdeg ℚ (⊥ : IntermediateField ℚ ℂ) = 0 :=
  have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ ℂ) := ⟨fun x => by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
    have : x = algebraMap ℚ _ q := Subtype.ext hq.symm
    rw [this]; exact isAlgebraic_algebraMap q⟩
  trdeg_eq_zero

/-- Sanity: the `n = 0` instance holds outright. -/
example : ∀ (z : Fin 0 → ℂ), LinearIndependent ℚ z →
    (0 : ℕ) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  fun _ _ => by simp

/-- Sanity: the bound is not idle. With `n + 1` in place of `n` the statement is false (at
`n = 0` the field is `ℚ`, of transcendence degree `0`). -/
example : ¬ ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ((n + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := by
  intro h
  have h0 := h 0 Fin.elim0 (linearIndependent_empty_type)
  have hs : (Set.range (Fin.elim0 : Fin 0 → ℂ) ∪ Set.range (Complex.exp ∘ Fin.elim0)) = ∅ := by
    ext x; simp
  rw [hs, adjoin_empty, trdeg_bot_eq_zero] at h0
  simp at h0

/-- Sanity: the hypothesis is not idle. Without linear independence the statement is false at
`z = ![0]` (the field is `ℚ(0, 1) = ℚ`). -/
example : ¬ ∀ (n : ℕ) (z : Fin n → ℂ),
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := by
  intro h
  have h1 := h 1 ![0]
  have hs : adjoin ℚ (Set.range (![0] : Fin 1 → ℂ) ∪ Set.range (Complex.exp ∘ ![0])) = ⊥ := by
    rw [adjoin_eq_bot_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i; exact zero_mem _
    · fin_cases i; simp
  rw [hs, trdeg_bot_eq_zero] at h1
  simp at h1

end Risch.Test.SchanuelStatement
