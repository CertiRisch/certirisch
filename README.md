<!-- BEFORE PUBLISHING: the lead's confirmation of the licence (Apache-2.0) and review of every claim below, then delete this line (notes/pre-release-plan.md §4, step P8). -->
<p align="center">
  <img src="assets/certirisch-logo.jpg" alt="Standing on the shoulders of giants" width="320">
</p>

# CertiRisch

**A verified Risch integration algorithm in Lean 4 and Mathlib.**

Given an integrand in one of the classes below, CertiRisch answers in one of three ways:

- `integral`: it returns an elementary antiderivative, with a proof that it is one;
- `notElementary`: it returns a proof that no elementary antiderivative exists;
- `refused`: it gives a reason, and the reason is itself proved.

The procedures are ordinary computable Lean functions. The theorems are stated about those
functions, so any answer computed by running them is covered.

Untrusted producers (heuristics, Python prototypes, search) supply only witnesses. Checkers inside
the procedures verify every witness, and each soundness theorem holds for any witness that passes.

Integrability of elementary expressions is undecidable in general (Richardson). So every result
below states its exact class of inputs, and some answers hold only under stated hypotheses (see
[Conditional answers](#conditional-answers)).

## What is proved

Every theorem named below is proved on `main`:

- there is no `sorry` in `Risch/` or `Test/`;
- every declaration in `Risch/` depends only on the axioms `propext`, `Classical.choice` and
  `Quot.sound` (`scripts/check_axioms.sh`, run on every merge).

The statements marked *pinned* are restated verbatim in `Test/*Statements.lean`. Those files check
each statement against the library's own (`rfl` on the type, plus a binder check). Negative-control
scripts show that a weakened statement is rejected.

### How answers are read

An `integral` or `notElementary` answer is a claim about a **realization** of the input: a
differential field `L` over an algebraically closed constant field `C` of characteristic 0, in
which the input is interpreted.

- `integral` means `HasElementaryIntegral L f`.
- `notElementary` means `¬ HasElementaryIntegralAnyConstants L f`: no elementary antiderivative
  exists, even after adjoining new constants.

Unless a section says otherwise, the claim holds in **every** realization. Analytic corollaries
transfer `notElementary` to germs of meromorphic functions (below).

### The transcendental side

**Rational functions.** `integrateRational_sound` (*pinned*) applies to every `f ∈ ℚ(x)`:
- an `integral` answer is a checked Liouville-form identity in `ℚ(x)`;
- otherwise the run reports that an algebraic extension is needed, giving a polynomial with no
  rational root that divides the log resultant;
- this is a soundness theorem, not a decision procedure.

**Exp/log towers over `ℚ(x)`** (tags `v1.0`–`v2.0`; ADR 0005, ADR 0006).

- **Input.** `f` in a tower of log steps (`t′ = u′/u`) and exp steps (`t′ = b′·t`), constants
  `ℚ`, no algebraic steps.
- `risch_sound` (*pinned*): every answer of `risch T f` holds in every realization `ρ`. A
  realization is a differential ring map into `L` whose constants are `C` and which generates `L`
  over `C`.
- `risch_ne_unknown` and `risch_ne_internal` (*pinned*): `risch` never answers `unknown`. So it is
  a decision procedure: it answers `integral` (with a checked certificate), `notElementary`, or
  `invalidTower`.
- `rischW_invalidTower_iff` (*pinned*): the answer is `invalidTower` exactly when the tower is irregular, that
  is, when it has a new constant.
- `risch_correct` (*pinned*): on a regular tower, realizations exist and every answer holds in each
  one.
- **Analytic reading.** `risch_notElementary_germ`: after a `notElementary` answer, no elementary
  germ is an antiderivative, for any differential ring map into the field of meromorphic germs at
  any point.

**From expressions** (ADR 0008).

- `integrateExpr_sound` and `integrateExpr_ne_failed` (*pinned*) apply to every exp/log expression
  in `x` with rational constants.
- The tower is built from the expression and checked.
- Otherwise the run gives a checked report: the expression is undefined, or it has a relation the
  builder does not handle.
- The claim is made in every exp/log structure in which the expression is defined.
- **Analytic reading.** `integrateExpr_notElementary_real`: at every real point where the
  expression is defined, no elementary germ there is an antiderivative.

**Exp towers over parametric constants: S2b** (ADR 0051, 0063, 0064).

The input is an exp/log expression over `FQ k = ℚ(c₀, …, c_k)`, run by `runE`. Its tower is built
and checked by the tower builder (ADR 0055: `buildFQ_complete` and `buildFQ_refused_meaning`, both
*pinned*).

- `integrateE_completeOn` (*pinned*): `runE` is complete on `S2bInW₂ rep` for every lawful
  representative `rep`. The structure `ExpCompleteOn` has three parts:
  - every answer is sound;
  - every valid input in the scope is decided;
  - every refusal means what it says.
- `integrateE_completeOn_repCanon` (*pinned*): the same, with no hypotheses, for the canonical
  representative.
- **The scope `S2bInW₂`** is the union of these:
  - the decidable shape class `sfIn` without logs inside exp arguments;
  - inputs whose builder run has an empty ledger;
  - inputs with no witness generator whose ledger constants are algebraically independent
    (`InTransClassI`; see [Conditional answers](#conditional-answers)).

  Every member is also required to be defined, with a transcendental chain, at some real point `r`
  and real parameter values (`InTransClass`).
- **Radical constants (N1) are not covered by a proved headline.** The signed statement
  `integrateE_completeOn_N1` (scope `S2bInW₂ ∨ S2bInN1`) is **known debt** (below). Proved instead
  is `integrateE_completeOn_N1_of_R2` (*pinned*): the same statement, plus one hypothesis (R2).

### The algebraic side

Each milestone is a `CompleteOn` theorem with the same three parts: sound on every input, total on
its scope, and refusals that mean what they say. The answers hold in every realization of the curve
(`AlgReal`: a differential field generated over an algebraically closed `C` by `x` and `y` with
`x′ = 1` on the curve). There are no conditional hypotheses on this side.

| Milestone | Headline | Scope: curve `yⁿ = T(x)` over `ℚ`, integrand `(Σ numᵢ(x)·yⁱ)/den(x)`, `den ≠ 0` |
|---|---|---|
| 1 (ADR 0054) | `completeOn_M1` (*pinned*) | `T` squarefree, `gcd(n, deg T) = 1`, genus ≥ 1; every residue rational; a rational base point found |
| 2 (ADR 0058) | `completeOn_M2` (*pinned*) | the same curves; residues algebraic over `ℚ`; with or without a rational base point |
| 3 (ADR 0060) | `completeOn_M3` (*pinned*) | Kummer curves: `T = S·Qⁿ` with `S` squarefree, any `n` and `deg T` (several places at infinity), genus ≥ 1 |
| 4 (ADR 0062) | `completeOn_M4` (*pinned*) | milestone 3's class, or smooth plane curves of class P (`n ≥ 3`, the shape and separability conditions of `ClassP`) |

## Conditional answers

Some answers on the transcendental side over parametric constants hold only under stated
hypotheses. The hypotheses are part of the theorems.

- **Algebraic independence of constants (the Schanuel boundary).**
  - Answers produced through a ledger of new constants (`ranGen`, `ranAbs`, and the radical route
    `ranRel`) assert their claim given `ResultE.Hyp`.
  - `ResultE.Hyp` asks for a reading of the ledger's constants that is consistent with exp and log:
    `LedgerConsistent` and `CertInA` for `ranGen` and `ranAbs`, `HypRad` for `ranRel`.
  - The scopes `InTransClassI` and `InTransClassN1` require the ledger's constants (such as `log 2`
    and `e^{√2}`) to be algebraically independent over the input's constants, at a real point.
  - These hypotheses are discharged only at the analytic readings below (`hyp_real`,
    `hyp_real_indep`). Answers that bypass the ledger (`viaP`) are unconditional.
- **Lawful representatives.** The parametric runs read constants through a representative
  `rep : FQ k → FQpair k`. The theorems assume it is lawful. `repCanon` is proved lawful, and
  `integrateE_completeOn_repCanon` has no hypothesis.

## Analytic readings

On the parametric side, completeness and the discharge of `Hyp` are stated at **analytic
readings**:

- `X r` is the identity germ at a real point `r`;
- `M (r : ℂ)` is the field of meromorphic germs at `r`;
- `cS r` is the exp/log structure of `M (r : ℂ)`;
- the parameters `c₀, …, c_k` take real values (`RealK κ`).

An input is in scope only if it is defined, with a transcendental chain, at some such reading.
`notElementary` answers transfer to the statement that no elementary germ at `r` is an
antiderivative.

## Known debt

The repository records its known debt in `notes/known-debt.md` (43 entries). Most are about cost or
duplicated code, not correctness. The items that affect what is claimed:

- **N1-S4 (entry 43).** For radical constants such as `√2` and `e^{√2}·e^{x²+√2}`, the signed
  completeness theorem `integrateE_completeOn_N1` is not proved.
  - `integrateE_completeOn_N1_of_R2` proves it given **R2**: the free entries of the run's ledger
    pass the run's freeness certificate (`freeE`).
  - Radical constants are paused.

## Trust model

What must be trusted:

- the Lean 4 kernel and the pinned toolchain (`lean-toolchain`: Lean 4.35.0);
- Mathlib `v4.35.0` and CompPoly, pinned in `lake-manifest.json`;
- **the definitions and theorem statements.** The compiler checks proofs, not whether a definition
  means what it should.

What is not trusted:

- No `implemented_by` or `extern` occurs in `Risch/`.
- No `native_decide` is used in a proof the headlines depend on (the axiom audit would show its
  auxiliary axiom).
- Untrusted producers, heuristics and the Python prototypes in `scripts/` only supply witnesses,
  which the procedures check.

How the definitions and statements were reviewed:

- Every definition that a headline depends on, and every headline statement, was signed off by
  the project lead after a design record (`notes/decisions/`, the ADRs).
- Each was then checked by independent review sessions (`notes/reviews/`, copied verbatim with how
  each finding was resolved).
- The signed statements are pinned by the statement checks.

The code and proofs were written by Claude Code sessions (Anthropic's Claude) under the lead's
direction. Definitions and statements are where the human review went.

## Continuous integration

- Every merge to `main` passes **local CI** (`scripts/ci_local.sh`, in a Podman container). It
  runs: the full build, the `sorry` scan, the import check, the axiom audit, the lemma map, the
  trust-base self-tests and statement checks, every test file, mutation self-tests and the
  kernel-checked examples.
- Each run's record is in `notes/ci-runs/<commit>.md`, naming the tree it covers.
- GitHub Actions (`ci.yml`) runs only by hand. GitHub's hosted runner cannot build the project
  within its limits, so the local records are the merge gate.
- The array-timing check is deferred to a dedicated machine.

## A note on `notes/` and `CLAUDE.md`

`notes/` and `CLAUDE.md` are a **candid working log, not documentation**.

- `CLAUDE.md` holds the working rules the sessions follow, many written after something went
  wrong.
- `notes/` holds design drafts, reviews (findings included), measurements and incident notes, as
  they were written.

They are published unedited because they show how the results were reached. For what is proved,
read the theorem statements, the ADRs' headline sections and this README.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`), with Mathlib and CompPoly pinned in `lakefile.toml` and `lake-manifest.json`. The
kernel-checked examples need about 13 GB of memory. `scripts/capped.sh` caps a single compile, and
local CI runs every compile under a 16 GB cap.

```bash
lake exe cache get                  # prebuilt Mathlib
lake build                          # the whole library
scripts/check_axioms.sh             # every declaration in Risch/ depends only on
                                    # propext, Classical.choice, Quot.sound
python3 scripts/check_imports.py    # every Risch/*.lean is imported from Risch.lean
python3 scripts/run_tests.py        # the Test/*.lean files
```

`scripts/ci_local.sh <commit>` runs the full local CI.

The Lake package is `CertiRisch`; its library is `Risch` (`import Risch`), and the Lean namespace is
`Risch`.

## History

This repository's history was rewritten before publication. The only change was to remove 16
copyrighted papers once committed under `sources/`.

- Commit ids cited in the notes and CI records are the pre-rewrite ones.
  `notes/history-rewrite-map.txt` maps each to its new id.
- Copyrighted sources are cited bibliographically in `sources/SOURCES.md` and are not
  redistributed.
- Release tags: `v0.1`–`v2.0` (rational functions, then exp/log towers) and `v3.0`, this
  publication (also the algebraic milestones 1–4, the tower builder and S2b).

## Licence

CertiRisch is licensed under the Apache License 2.0 (`LICENSE`), as Mathlib is. Third-party material
keeps its own licence:

- Rubi's integration test suite: MIT (`sources/rubi-*/LICENSE`,
  `corpus/LICENSE-rubi-testsuite.txt`).
- SymPy test integrands: 3-clause BSD (`sources/sympy-1.14.0-LICENSE.txt`,
  `corpus/LICENSE-sympy-test_risch.txt`).
- Three arXiv papers: CC BY 4.0 (`sources/SOURCES.md`).
