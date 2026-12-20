import Mathlib.Data.Nat.Find
import Risch.Lint.DroppedHyp

/-!
# `Nat.find`'s compiled code: a constant-stack loop (known debt 27 step 0, 2026-12-08)

Mathlib's `Nat.find` is `(Nat.findX H).1`, and `Nat.findX` is a `WellFounded.fix`. Its compiled
code recurses through closures, one stack frame pair per candidate, so a long search aborts the
process with a stack overflow, compiled as well as interpreted. Amendment S′'s `searchPt`
(`Risch/TB/Interface.lean`) did this on 9 of 20 sampled Rubi inputs (ADR 0051, known debt 27's
scoping, step 0).

This file changes no definition. It gives `Nat.find` a tail-recursive implementation,
`natFindImpl`, with a proof that the two are equal (`@[csimp]`, as route A's `findFirst_eq_impl`;
signed off by the lead, 2026-12-08). Code compiled in a module that imports this file runs the loop;
proofs still see `Nat.find` and use its lemmas. **Every module whose definitions call `Nat.find` at
run time imports it** (checked 2026-12-08): `TB/Interface` (`searchPt`; `S2b/PtDyn` and
`Roots/FQ/Roots` through it), `NumField/ServiceNF`, `G5/K/ServiceQ`, `AlgC/M2/Defs`,
`AlgC/M2/RB/Run2`, `AlgC/M3/Bodies`, `FF/CanonDefs` (whose `findFirst` keeps its own `@[csimp]`).
-/

namespace Risch

/-- The first `i ≥ j` with `p i`, as a tail-recursive loop, with its minimality. -/
def natFindFrom {p : ℕ → Prop} [DecidablePred p] (h : ∃ i, p i) (j : ℕ) (hj : ∀ i < j, ¬ p i) :
    {i // p i ∧ ∀ i' < i, ¬ p i'} :=
  if hp : p j then ⟨j, hp, hj⟩
  else natFindFrom h (j + 1) (fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hj i hi
    · exact hp)
termination_by Nat.find h - j
decreasing_by
  have : j < Nat.find h := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with hl | he
    · exact hj _ hl (Nat.find_spec h)
    · exact hp (he ▸ Nat.find_spec h)
  omega

/-- `Nat.find`'s compiled implementation. -/
def natFindImpl {p : ℕ → Prop} [DecidablePred p] (h : ∃ i, p i) : ℕ :=
  (natFindFrom h 0 (fun _ hi => absurd hi (Nat.not_lt_zero _))).1

/-- The loop computes `Nat.find`, so the compiler may run `natFindImpl` for `Nat.find`. -/
@[csimp] theorem natFind_eq_impl : @Nat.find = @natFindImpl := by
  funext p _ h
  show Nat.find h = (natFindFrom h 0 _).1
  have r := (natFindFrom h 0 (fun _ hi => absurd hi (Nat.not_lt_zero _))).2
  exact (Nat.find_eq_iff h).2 ⟨r.1, r.2⟩

end Risch
