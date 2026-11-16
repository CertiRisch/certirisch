# ADR 0034 amendment A (deferred): answer-completeness for leaves, decisiveness over correct strategies

**Status:** **deferred to S5/S6** (lead, 2026-11-16, on ADR 0036's review H2), not proposed for
sign-off now. Earlier: proposed provisionally (lead, 2026-11-16: "S27's route provisionally,
pending the review"). ADR 0036 (S1) does not need it: its S25 is proved from S26 (the transcendental
core never answers `unknown`). It is decided at the first stage where `unknown` is reachable, on a
real example.
- **Route (d), checked in ADR 0036 §4.2 (E8, proved),** may make it unnecessary. v1's procedure specs
  give the descent lemma for `int` and `li`, and for `rde` with a ℚ-log coefficient. With a semantic
  `no` in the implemented answer types, and `rde` presented by ℚ-log data, `OkComplete (Comp T)`
  holds on regular towers, so ADR 0034 stays unamended. **ADR 0036 recommends route (d) first.**
- **If this amendment is taken instead,** the review's H2 (a)–(b) apply:
  - `ImplDecidesC` must be a hypothesis or field (ADR 0036's S27 now has it);
  - S8 needs a generic S8′ taking S27's path-decisive strategy in place of `OkComplete`;
  - S14's second form must be restated path-locally (`DecisiveOn τ (spec …)` in place of
    `∀ q, τ q ≠ none`).

  These are changes to signed-off statements (corrections, not weakenings: the review), each
  needing sign-off.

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
