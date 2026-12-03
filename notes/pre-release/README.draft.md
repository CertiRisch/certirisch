<!-- BEFORE PUBLISHING: update the Status table to milestone 3's results (notes/pre-release-plan.md §4, step P8), then delete this line. -->
<p align="center">
  <img src="assets/certirisch-logo.jpg" alt="Standing on the shoulders of giants" width="320">
</p>

# CertiRisch

**A verified Risch integration algorithm in Lean 4 and Mathlib.**

Given an integrand, CertiRisch either returns an elementary antiderivative together with a proof
that it is one, or a proof that no elementary antiderivative exists. Where it cannot decide, it
refuses, and the refusal is itself a theorem: every refusal states a reason, and the reason is
proved true. Every answer carries its proof; nothing is trusted on the procedure's word.

The decision procedures are ordinary computable Lean functions (`Risch.risch`, `integrateM1`,
`integrateM2`, …), and their headline theorems are stated about those functions, so an answer
computed by running them is covered by the theorem. Untrusted producers (fast heuristics, Python
prototypes) only supply witnesses, which checkers inside the procedure verify.

Integrability is not decidable for every elementary expression (Richardson's theorem), so each
result below states its exact class of inputs.

## Status (2026-12-03)

Every headline below is proved in Lean with no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (checked by `scripts/check_axioms.sh` on every merge).

| Area | Headline | Exact scope | State |
|---|---|---|---|
| Rational functions | `integrateRational_sound` | `f ∈ ℚ(x)` | done (tag `v0.2`) |
| Transcendental: exp/log towers | `risch_sound`, `risch_ne_unknown`, `risch_ne_internal`, `rischW_invalidTower_iff` | constants `ℚ`, base `ℚ(x)`; `f` in a tower of log steps (`t′ = u′/u`) and exp steps (`t′ = b′·t`), no algebraic steps; answers hold in every realization over an algebraically closed `C` of characteristic 0. `risch` is a decision procedure here: it answers `integral` (with a checked certificate), `notElementary`, or `invalidTower` (with a witness, exactly when the tower is irregular), and never `unknown` | done (tags `v1.0`–`v2.0`) |
| From expressions | `integrateExpr_sound`, `integrateExpr_ne_failed` | exp/log expressions in `x`: the tower is built and checked from the expression; otherwise a checked report (undefined, or a relation the builder does not handle) | done (`v2.0`) |
| **Algebraic, milestone 1** | `completeOn_M1 : CompleteOn S1b integrateM1` | curves `yⁿ = T(x)` over `ℚ`, `T` squarefree, `n ≥ 2`, `gcd(n, deg T) = 1` (one place at infinity), any genus `≥ 1`; integrands `(Σ numᵢ(x)·yⁱ)/den(x)`, `den ≠ 0`; **every residue rational**; a rational base point found by `basePt`. On this class it never refuses, and every `integral` and `notElementary` answer holds in every realization | done (2026-11-23) |
| **Algebraic, milestone 2** | `completeOn_M2 : CompleteOn2 S2 integrateM2` | the same curves (`S2`: `superM1 ∧ den ≠ 0`), with **residues algebraic over `ℚ`** (the log part over the residues' number field) and curves **with or without** a rational base point; inputs over `ℚ`. Nothing in `S2` is refused | done (2026-12-02) |
| Tower builder (ADR 0055) | `buildFQ_complete`, `buildFQ_refused_meaning`, `towerBuilderFQ` | exp/log expressions over parametric constants `FQ k`: builds and checks the tower for every expression that is defined at a real specialization, has a transcendental chain and is in the builder's class; every refusal means what it says | done (2026-11-29) |
| S2b: exp towers over parametric constants (ADR 0051) | headline C-S2 (not yet proved) | `risch`'s exp path over a constant field `K₀` (first `FQ k`), with the tower builder as front end | in progress: stages F, A, E, M, R merged (2026-12-01–03); W, C, P and the statement check remain |
| Algebraic, milestone 3 (ADR 0060) | — | class K1: `yⁿ = T`, `T` squarefree, any `n` and `deg T` (several places at infinity) | design signed off 2026-12-02; first stage merged 2026-12-03 |

The detailed record of each result (exact statements, what each depends on, the corpus runs) is in
`notes/decisions/` (the ADRs) and `PLAN.md`. The statements of every headline are pinned
verbatim in `Test/*Statements.lean`.

## How it is built

The code and proofs were written by Claude Code sessions (Anthropic's Claude) under my
direction. I set the scope, made the design decisions and signed off every definition and every
headline statement; the compiler checks the proofs, but a wrong *definition* would make a true
theorem mean the wrong thing, so the definitions and statements are where human review goes.
The process:

- **Design records (ADRs)** for every stage, with a pre-sign-off checklist: degenerate inputs,
  honest-input controls, path coverage, failure-site tables, non-vacuity.
- **Independent review sessions**: separate sessions, briefed only with the design, review each
  ADR before sign-off; their reports are copied verbatim into `notes/reviews/`, with how each
  finding was resolved.
- **Signed-off statement checks**: each signed statement is pinned in a `Test/*Statements.lean`
  file, with negative-control scripts showing that a weakened statement is rejected.
- **Mutation testing** (`scripts/mutate_common.py`): each stage's tests must catch deliberate bugs
  in the definitions; survivors are argued equivalent or fixed.
- **Local CI** gates every merge to `main`: the full build, the axiom audit, the lemma map, every
  test file, the kernel-checked examples and the statement checks. Its records are in
  `notes/ci-runs/`.

## A note on `notes/` and `CLAUDE.md`

`notes/` and `CLAUDE.md` are a **candid working log, not documentation**. `CLAUDE.md` holds the
working rules the sessions follow, many of them written after something went wrong, and `notes/`
holds design drafts, reviews (findings included), measurements, incident notes and status notes,
as they were written. They are published as they are because they show how the results were
reached. For what is proved, read the theorem statements and the ADRs' headline sections.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean 4.35.0); Mathlib `v4.35.0` and CompPoly are pinned in `lakefile.toml` and
`lake-manifest.json`. A full build of the project (Mathlib prebuilt) peaks at about 7–8 GB of
memory.

```bash
lake exe cache get                  # prebuilt Mathlib
lake build                          # the whole library
scripts/check_axioms.sh             # every declaration in Risch/ depends only on
                                    # propext, Classical.choice, Quot.sound
python3 scripts/check_imports.py    # every Risch/*.lean is imported from Risch.lean
python3 scripts/run_tests.py        # the Test/*.lean files
```

`scripts/ci_local.sh <commit>` runs the full local CI in a Podman container.

## History

This repository's history was rewritten before publication to remove 16 copyrighted papers that
were once committed under `sources/`; nothing else changed. Commit ids cited in the notes and CI
records are the pre-rewrite ones: `notes/history-rewrite-map.txt` maps each to its new id.
Copyrighted sources are cited bibliographically in `sources/SOURCES.md` and never redistributed.

## Licence

Apache License 2.0 (`LICENSE`), as Mathlib. Third-party material keeps its own licence: Rubi's
integration test suite (MIT, `sources/rubi-*/LICENSE`, `corpus/LICENSE-rubi-testsuite.txt`), SymPy
test integrands (3-clause BSD, `sources/sympy-1.14.0-LICENSE.txt`,
`corpus/LICENSE-sympy-test_risch.txt`), and three arXiv papers under CC BY 4.0 (`sources/SOURCES.md`).
