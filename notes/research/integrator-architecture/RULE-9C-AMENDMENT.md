# CLAUDE.md amendment: rule 9c — v3.1 (wording per ADR 0034's reviews M4 and re-review M2; signed off by the lead, 2026-11-16)

> **A proposal only. CLAUDE.md is not changed.** If signed off, it lands as a documentation-only
> merge (rule 12) touching only CLAUDE.md's rule 9c. Source: the lead's decision on ARCHITECTURE.md
> v2 (2026-11-15), and the review's H3 (`notes/reviews/2026-11-15-arch-spike.md`).

## Why

Rule 9c says that any output that cites a sub-problem must use sub-problems "computed by the run
from `f`, never chosen".

The architecture review (H3) showed this is not what a run with checked witnesses gives in
general. When a stage receives a checked answer and continues, its later sub-problems, and so the
cited ones, may depend on *which* checked answer it received. Bronstein leaves such choices free:
- a basis of a parametric RDE's solution space;
- `wᵢ` "up to multiplication by an element of `C̄k`" (B90 p.142);
- "any solution" of (S) (p.145).

What can be proved (`proto/Compose2.lean`):
- `cited_congr`: the cited questions are a function of `f` and of the checked answers on the run's
  path;
- `cited_invariant`: if each checker accepts at most one answer per question (canonical answers),
  the cited questions depend only on `f` and on *which* questions were answered.

**The lead's decision (2026-11-15):**
- option (b) as the general rule;
- (a), canonical witnesses, required for any statement claiming completeness or an `unknown`-iff.

## Proposed text

Replace rule 9c's paragraph "**Any output that cites or depends on a sub-problem** … satisfied every
weaker statement)." with:

> **Any output that cites or depends on a sub-problem** (certificates, `unknown` reasons, cited
> questions) must use sub-problems **computed by the run from `f` and from the checked answers the
> run has received**, never chosen by a producer outside a checker. Its statements must say so:
> the driver's body equations fix where each cited sub-problem comes from (ADR 0005 P11.14–P11.15;
> review 3's fakes cited chosen questions and satisfied every weaker statement).
> - **Dependence on checked answers must be stated.** A statement about cited questions names
>   the checked answers they may depend on (e.g. "a function of `f` and of the checked answers on
>   the run's path"). Where a stage receives a choice the mathematics leaves free (a basis, a
>   solution, a normalization up to constants), that freedom is part of the statement, not
>   hidden.
> - **Completeness and `unknown`-iff statements are invariant under the choice of correct
>   answers.** Any statement that claims completeness, totality, or an iff for `unknown` (in the
>   shape of `risch_unknown_iff`) must hold whichever **correct** answers (answers whose stated
>   meaning holds; not necessarily checkable) the run's questions receive, and say so, in one of two
>   forms:
>   - **(a) canonical checked answers:** the checker accepts **at most one** answer per question
>     (e.g. a reduced row-echelon basis over the constants, a normalized log part, recomputation of
>     a verified procedure); the statement is about the canonical checked answers, and the cited set
>     is invariant under them (ADR 0034 S6 `cited_invariant`); or
>   - **(a′) the ∀-choice form:** the statement is proved for **every** correct answer function
>     (e.g. every correct, decisive oracle, as `runUW_int_iff_of_correct`), **or is proved in the
>     library as an instance of such a lemma** (e.g. `risch_unknown_iff`, whose right-hand side
>     uses `trueOracle`: `runUW_trueOracle_int_iff` is proved from `runUW_int_iff_of_correct`, on
>     `main` since `4bcf2fe`).
>
>   A statement whose *conclusion* mentions cited questions (e.g. `risch_unknown_local_iff`'s
>   `q.Good`) also needs those questions computed by deterministic, verified procedures, or by
>   canonical answers. "Computed from `f`" means: by the specification program for `f` (its
>   signature) with the library's fixed oracle (ADR 0034 §7.1).
> - (The provenance-body sign-off, under "Definitions need human sign-off", is unchanged: the
>   type system enforces neither form.)
> (Lead, 2026-11-15, on the integrator-architecture review's H3.)

## What it changes for existing work

*Our reading* (not audited per ADR):
- **v1/P11b (audited, `audit/AUDIT-9C.md`):**
  - **The cited `PLDQ`s are a function of `(T, f)`:** `combFam` is deterministic Lean code.
  - **PLD yes-answers are not canonical** (`z` is free up to a constant), and `cancelExpStage`/
    `intExp` build sub-problems from `z`. So the cited sets may depend on the choice, and (a)
    fails.
  - **`risch_unknown_iff`'s truth does not depend on the choice.** Its proof is generic in the
    oracle; `runUW_int_iff_of_correct` is proved in scratch for every correct, decisive oracle. So
    it meets **(a′)** once that lemma is in the library: a proof-only addition of about 40 lines,
    with no signed-off statement changed.
  - `risch_unknown_local_iff`'s cited `q` comes from `combFam`, deterministic.
  - **Done:** `runUW_int_iff_of_correct` is on `main` (`4bcf2fe`, record `05865d5`), and
    `runUW_trueOracle_int_iff` is proved from it. So `risch_unknown_iff` meets (a′) as an instance
    proved in the library; no restatement of the headline is needed.
- **Entry points with producer witnesses** (Hyp…JacK, GC): these cite no questions today. Their
  refusals are characterized, not cited. Nothing changes until they gain `unknown` answers.
- **New stages** (S0 onward): every `unknown`-iff or completeness statement plans canonical
  witnesses from the start (the lead's decision 2).
