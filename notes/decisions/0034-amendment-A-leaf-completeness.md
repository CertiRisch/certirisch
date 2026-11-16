# ADR 0034 amendment A (proposed): answer-completeness for leaves, decisiveness over correct strategies

**Status:** **proposed** (lead, 2026-11-16: "S27's route provisionally, pending the review"). It is
not signed off, and it amends a signed-off obligation of ADR 0034. Raised by ADR 0036 (S1) §4.2,
where the full argument and the Lean statements are (Appendix A there: `ImplDecidesC`,
`exists_decisive_correct_leaves`, `pld_okComplete`).

## The obligation amended

ADR 0034 §4.1, obligation 2, as resolved for the re-review's H1 (v2.2):
> **`OkComplete (Comp T)`**: every question of the composed class (every leaf class **and every
> implemented class**) has a *true* answer.

§6.3's row "**`OkComplete`** for **every class in `Comp T`** (leaf and implemented)" says the same.

## Why it cannot be met as stated (ADR 0036 §4.2)

- **S1's implemented classes** (`li`, `rde`, `int`) have **positive-only** answers: solutions in
  the tower's own data, `Lvl n`.
- **Their pessimistic assumptions quantify over every model** `MO C n`. That is the realization-
  independent form ADR 0034 §6.3 asks for, and the stated alternative to a descent lemma.
- So `OkComplete` for them means "a solution in `Lvl n`, or none in any `MO C n`". **That is the
  descent lemma.** The model-wide `Pess` avoids it for soundness, but not for this obligation.
- **There is also a mismatch:** ADR 0034's `ImplDecides` quantifies over *checked* lower
  strategies, while S8/S14's strategies are only *correct*. A correct leaf `no` may fail a
  recomputing checker.

## The amendment

Replace obligation 2, and §6.3's `OkComplete` row, with:

> 2′. **`OkComplete` for the leaf classes** (every leaf question has a true answer), **and every
> implementation decides over correct strategies** (`ImplDecidesC`: with the level below answered
> correctly on its path, it returns an answer satisfying `Ok`, or an explicit `no`). Then, with the
> leaves answered, no implemented question is on the specification program's path (S20's argument,
> over correct strategies). A correct strategy decisive on that path exists (ADR 0036 S27), and it
> is the strategy S8 needs. **Implemented classes need no `OkComplete`.**

`ImplDecidesC` is added to item 13's list of completeness obligations, beside `ImplExact` and
`ImplDecides`. Checklist item 13 itself waits for its own sign-off.

## What changes, and what does not

- **Unchanged:**
  - every S0 definition and proved statement (S1–S10, S15–S20);
  - S8, which still takes `OkComplete` of its class;
  - S14's statement.
- **Changed:**
  - **how S14's obligations are discharged:** S8 is applied with S27's strategy instead of S9's,
    and `OkComplete` is required of the leaves only;
  - **a new per-implementation obligation for completeness:** `ImplDecidesC`.
- **The descent lemma stays optional.** It is the alternative: a positive-and-negative answer type
  for implemented classes, made `OkComplete` by descent.

## Evidence in ADR 0036's draft

- `pld_okComplete` (proved): every leaf (`pld`) question has a true answer, by excluded middle with
  the conditional `no` meaning.
- `ImplDecidesC` (defined) and `exists_decisive_correct_leaves` (S27, a goal for S1's M4).
