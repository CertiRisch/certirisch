# Proposed CLAUDE.md amendment: rule 9c (for the lead's sign-off)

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
> - **Completeness and `unknown`-iff statements require canonical witnesses.** Any statement that
>   claims completeness, totality, or an iff for `unknown` (in the shape of `risch_unknown_iff`)
>   holds only over answers whose checker accepts **at most one** answer per question. Examples:
>   a reduced row-echelon basis over the constants, a normalized log part, or recomputation of a
>   verified procedure. The statement carries the invariance lemma that the cited questions do
>   not depend on which checked answer was given (ARCHITECTURE.md v2 §2.8, `cited_invariant`).
> - (The provenance-body sign-off, under "Definitions need human sign-off", is unchanged: the
>   type system enforces neither form.)
> (Lead, 2026-11-15, on the integrator-architecture review's H3.)

## What it changes for existing work

*Our reading* (not audited per ADR):
- **v1/P11b:** the cited `PLDQ`s are computed by stages from `f` and from the lower levels'
  answers.
  - Where those answers come from verified procedures, they are canonical by recomputation (the
    `stepLogW` pilot, `pilot/PILOT.md` §3).
  - **Not audited:** whether every answer `risch_unknown_iff` depends on is canonical. For example,
    the PLD oracle's `yes m z` has `z` free up to a constant factor, and later stages could depend
    on the chosen `z`.
  - **Before sign-off, an audit should either confirm `risch_unknown_iff` meets the stricter
    clause, or record the normalization it needs.**
- **Entry points with producer witnesses** (Hyp…JacK, GC): these cite no questions today. Their
  refusals are characterized, not cited. Nothing changes until they gain `unknown` answers.
- **New stages** (S0 onward): every `unknown`-iff or completeness statement plans canonical
  witnesses from the start (the lead's decision 2).
