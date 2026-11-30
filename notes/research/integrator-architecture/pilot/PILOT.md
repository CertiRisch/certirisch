# The `stepLogW` one-level pilot: report

> Scratch (2026-11-15; ARCHITECTURE.md v2 §2.7, the lead's decision 2). File: `Pilot.lean`,
> compiled with `lake env lean` from the spike worktree after
> `lake build Risch.P11b.Spec.RunWAll` (exit 0, 2,934 jobs). Never to be merged.

## 1. What was done

`stepLogW`'s spec was re-expressed in Compose2's model.

**Question classes** (`probs`). Two classes at level `n`:
- `li α`: LimitedIntegrate against `η₀ = Du/u`;
- `down a`: integration one level down.

Their **Spec-typed answers** are the level below's own answer types (`LIAnswer`, `RunResU`). Each
answer has a meaning `Ok`:
- a `no` means exactly `stepLogW_sound`'s hypotheses `hLI` / `hdno`;
- positive answers mean `True`. `ippLoop3` re-checks a `sol` itself, and an `int` is checked at
  the top, as `stepLogW_sound` states only `no`/`undecided`.

The **pessimistic assumptions** `Pess` are the same `no`-meanings.

The **checker** accepts a `no` only if the verified lower procedure (`LI`, `down`) gives exactly
that answer. That is *recomputation*, so the checker is **canonical**, and Compose2's
`cited_invariant` applies.

**The decision tree.** `ippProg` (the IPP loop) and `stepLogWProg` (the step), with a named
continuation `downK`.

**Refinement.**
- `ipp_eq`: the tree's loop equals `ippLoop3` with callbacks built from the strategy.
- `eval_eq`: for every **checked** strategy that is **admissible on its path**, the tree's result
  **equals** `stepLogW T' u hu (liOf σ) (downOf σ) f`. That is the full result, not only the
  verdict.

**Soundness in the model.** `stepLogWProg_sound : SoundProg spec (stepLogWProg f)`, under
`IsRegularTower`. It is derived from the existing `stepLogW_sound`, applied to the callbacks
`liOf σ`/`downOf σ`, with **no new mathematics**.

**Negative controls** (rule 9):
- the checker rejects `fail`, `undecided`, `internalError`, and a `no` the verified procedure did
  not give;
- a strategy handing out `internalError` is not `Checked`.

## 2. Results

- **Compiles, no `sorry`.** `#print axioms`: `stepLogWProg_sound` and `eval_eq` depend on
  `[propext, Classical.choice, Quot.sound]`.
- **Size** (364 lines in total):

  | part | lines |
  |---|---|
  | Compose2's core, inlined (a scratch file cannot import another) | 57 |
  | definitions: classes, `Ok`/`Pess`, `ippProg`, `downK`, `stepLogWProg`, `liOf`/`downOf` | 136 |
  | refinement: `ipp_eq`, `eval_eq` | 83 |
  | soundness: `spec`, `stepLogWProg_sound` | 52 |
  | negative controls | 21 |

  For comparison: `stepLogW_sound` is 65 lines, plus its two case lemmas (about 60).
- **Effort:** about an hour of proof work, with about ten compile iterations; each compile takes
  about 3 s once the closure is built. **The mathematics was free.** All the effort was proof
  engineering:
  1. **`probs` must be reducible** (`abbrev`). Otherwise `LQ.down a₀ : LQ n` does not elaborate
     as a question of `probs …` inside motives.
  2. **The goal contains `stepLogW`'s own body,** whose `.int` term is type-correct only up to
     `Lvl (n + 1) = Frac (Lvl n)` and the `Derivation ℤ` instance path (the project's diamond,
     `notes/mathlib-diamond.md`). **Every `rw`/`simp` on such a goal fails its motive check.**
     - The workaround: a named continuation (`downK`), `Prog.eval_ask` applied by `refine …
       .trans`, `delta`, `dsimp only` (zeta and iota), `generalize` + `cases` on variables, and
       `rfl`.
     - The same pattern will recur for every provenance body (`stepExpR`, `paramPrimX0`, …).
  3. **The callbacks need a classical guard** (a missing answer becomes `no` when the pessimistic
     assumption holds). `stepLogW_sound`'s hypotheses are global, while admissibility holds only
     on the path. Refinement is then proved under admissibility.

## 3. Findings for S0/S1

- **The model fits a real step with no change to the step, its signed-off body, or its proof.**
  The tree duplicates `stepLogW`'s control flow, and `eval_eq` proves it equal to the real body.
  So no second trusted body is introduced, and a drift between the two fails the proof.
- **Verified lower levels give canonical answers for free.** A checker that recomputes a verified
  procedure accepts exactly one answer. **Rule 9c option (a), canonical witnesses, therefore holds
  automatically wherever the level below is a verified procedure.** It costs a normal form only
  where the level below is a producer with a checker (certificates, bases, log parts).
- **One level loses the lower level's leaf citations.** A lower `undecided` (with its `PLDQ`
  list) appears here as a missing answer to the level-`n` question, so the level-`n` question is
  cited. To cite the *leaf* `PLDQ`s, the lower level must itself be a tree, flattened in by
  `flatten_sound`/`implSound_comp`. For `drvs`'s `li`, that means expressing `paramPrimX`/
  `paramExpX` and the oracle as trees too: the multi-level part of S1.
- **Marginal cost per step:** about 135 lines of refinement + soundness, plus the step's tree
  (about 50–80), given an existing step spec. P11b has about 10 provenance bodies. S1's
  re-expression would be **about 2,000–3,500 lines**, within S1's 5,000–10,000 estimate.
- **Proposed S1 coding rule:** state provenance bodies' continuations as named functions (no
  behaviour change), or prove equation lemmas for them once, so that refinement proofs need no
  `delta`/`generalize` gymnastics. *This touches signed-off bodies only by a definitional
  refactor; sign-off is still required (CLAUDE.md).*
- **Stop trigger S0 (pilot over 2× the step's current spec):** the step's spec, `stepLogW_sound`
  plus its case lemmas, is about 125 lines. The pilot's step-specific part (definitions,
  refinement, soundness: 271 lines) is about **2.2×**, just over the trigger. Two causes: a
  one-time cost (inlined core, the diamond workaround learned) and the duplicated control flow.
  *For the lead:* the trigger is narrowly exceeded on a first instance. I expect the second
  (`stepExpR`) to fall under it once the pattern is known, but this is not measured.
