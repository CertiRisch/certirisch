import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Risch.Lint.DroppedHyp

/-!
# Schanuel's conjecture, as a proposition (not assumed)

`SchanuelConj` states Schanuel's conjecture over `ℂ`: if `z₁, …, zₙ` are linearly independent over
`ℚ`, then `ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`.

**Status (2026-12-13).** OpenAI claims a proof, formalized in Lean
(`OAI.NumberTheory.Transcendence.schanuel`, repository `openai/math`, commit `0a7d702`). That proof
is **external and not imported**. Nothing in `Risch/` assumes `SchanuelConj`: there is no axiom, and
the project's three-axiom claim (`propext`, `Classical.choice`, `Quot.sound`) is unchanged. Results
that need it take `SchanuelConj` as an explicit hypothesis. Sources, versions and the status of
independent checks: `notes/2026-12-13-schanuel-claim.md`.

**Faithfulness.** The body is OpenAI's challenge statement (`lean/ComparatorChallenges/Schanuel.lean`
at `0a7d702`), with its binders `(n) (z) (h)` written as `∀ n z, h →` and `cexp` spelled
`Complex.exp`. It uses Mathlib definitions only (`LinearIndependent`, `Algebra.trdeg`,
`IntermediateField.adjoin`, `Complex.exp`). Their pinned Mathlib (`d13f23b7`, Lean v4.34.1) differs
from ours (v4.35.0), so "the same statement" means the same text elaborated against our Mathlib.
`Test/SchanuelStatement.lean` pins the body and states their theorem's type verbatim as a
consequence; `scripts/test_schanuel_statement.py` is its negative control.
-/

namespace Risch.Transcendence

open IntermediateField

/-- **Schanuel's conjecture** (over `ℂ`; not assumed anywhere). For every `n` and every `ℚ`-linearly
independent `z : Fin n → ℂ`, the field `ℚ(z, exp ∘ z) ⊆ ℂ` has transcendence degree `≥ n` over `ℚ`.
(Proposition only; signed off by the lead, 2026-12-13.) -/
def SchanuelConj : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end Risch.Transcendence
