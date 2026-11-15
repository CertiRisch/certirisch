/-
Architecture spike prototype P2 (scratch only). STATEMENT SHAPES ONLY: the two step lemmas are
`sorry` on purpose (this file checks that the statements typecheck and read as intended; it is
not a proof and is never to be merged).

Question: can "a realization of a level" be one generic definition, so that the per-level
non-vacuity obligations of the architecture (ARCHITECTURE.md §2.6) are two lemmas, one per step
kind, instead of one `exists_*Realization` per entry point?
-/
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open scoped Differential

namespace Arch

/-- An executable level: a field `E` (normal forms, decidable equality) with its derivation as a
*value* (CLAUDE.md: never a global `Differential` instance for tower levels). -/
structure Lev where
  E : Type
  [fld : Field E]
  [deq : DecidableEq E]
  D : Derivation ℤ E E

attribute [instance] Lev.fld Lev.deq

/-- A realization of a level in a differential field `L` with constants exactly `C`: the shape of
`Risch.Realization`, `HypRealization`, `GReal`, … stated once. -/
structure Real (k : Lev) (C L : Type) [Field C] [Field L] [Differential L] [Algebra C L] where
  ρ : k.E →+* L
  deriv : ∀ a, ρ (k.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- An algebraic step over a level: `k[Y]/(f)` with `f` irreducible (certified by a checker such
as `checkIrr`), carried as a new level with its extended derivation. -/
structure AlgStep (k : Lev) where
  f : Polynomial k.E
  irr : Irreducible f
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  y : up.E
  root : f.eval₂ emb y = 0

/-- **Non-vacuity of an algebraic step (shape).** Every realization of the level below extends,
for *each* root of `ρ f` (each branch), to a realization of the step, over the same algebraically
closed constants. No regularity hypothesis: an algebraic step adds no constants
(`constants_of_algebraic`, `Risch/NonVac/Algebraic.lean`). -/
theorem AlgStep.extends {k : Lev} (s : AlgStep k) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (R' : Real s.up C L')
      (ι : L →+* L'), ∀ a, R'.ρ (s.emb a) = ι (R.ρ a) := by
  sorry

/-- A transcendental step's regularity, as a decided predicate on the step (ADR 0006's
`IsRegularTower`, one level at a time): every constant of the new level comes from below. -/
def Regular {k : Lev} (up : Lev) (emb : k.E →+* up.E) (kconst : Set k.E) : Prop :=
  ∀ a : up.E, up.D a = 0 → ∃ b ∈ kconst, a = emb b

/-- **Non-vacuity of a monomial step (shape).** Needs regularity (ADR 0005's `MO` model). -/
theorem monoStep_extends {k up : Lev} (emb : k.E →+* up.E) (kconst : Set k.E)
    (hreg : Regular up emb kconst) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (R' : Real up C L')
      (ι : L →+* L'), ∀ a, R'.ρ (emb a) = ι (R.ρ a) := by
  sorry

end Arch
