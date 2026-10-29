# CLAUDE.md

Instructions for Claude Code working in this repository. Read this first,
then `PLAN.md`. This file holds the rules; `PLAN.md` holds the roadmap.

## Project

A Lean 4 / Mathlib formalization of the Risch algorithm, starting with
rational integration and then transcendental exp/log towers over a field with
decidable constants. Scope and non-goals: `README.md`, `PLAN.md` §2,
`notes/feasibility.md`.

## Commands

```bash
lake build                          # full build; must be green before any commit
lake build Risch.Rational.Derivation   # build one module while iterating
lake env lean path/to/File.lean     # check a single file
scripts/check_axioms.sh             # axiom audit
```

Every `.lean` file under `Risch/` must be imported (directly or transitively)
from `Risch.lean`, so `lake build` and CI cover it.

The Lean toolchain and Mathlib are pinned (`lean-toolchain`,
`lake-manifest.json`, currently Mathlib v4.35.0). Never run `lake update` or
change these files unless the human explicitly asks.

## Hard rules

1. **No invented names.** Before using any Mathlib lemma or definition,
   confirm it exists on the pinned version with `#check` or loogle. This
   applies to docs too: `notes/lemma-map.md` may mark something `mathlib` only
   with a name you have `#check`ed.
2. **No `sorry` on `main`.** Scratch work with `sorry` stays on a branch and is
   never reported as done.
3. **Axiom policy.** Declarations in `Risch/` may depend only on `propext`,
   `Classical.choice`, and `Quot.sound`. Anything else fails CI, including
   `sorryAx` and `Lean.ofReduceBool` (from `native_decide`), unless the human
   has whitelisted that specific use.
4. **Small commits.** One definition or one theorem per commit, with a message
   saying what was proved and what was not.
5. **Report honestly.** Never mark a checkbox in `PLAN.md` done unless you ran
   the check that proves it. When summarizing work, say exactly which commands
   you ran and what they output.
6. **Respect read-only requests.** When asked for an audit or review, change
   no files. When asked for specific fixes, change only those; list anything
   else you notice instead of fixing it.
7. **Keep git clean.** New files you create get committed with the work that
   uses them. Don't leave work untracked.

## Definitions need human sign-off

The compiler catches wrong proofs, not wrong definitions. **Stop and ask
before creating or changing** any of these:

- anything in `Risch/DifferentialAlgebra/` (derivations, constants, monomials,
  towers, elementary extensions, `HasElementaryIntegral`);
- any `instance` of `Differential` (instances are global and silently
  change meaning elsewhere);
- `Risch/Certificate/Checker.lean` and the certificate language;
- the statement (not the proof) of any headline theorem: Liouville,
  `risch_sound`, `integrateRational_sound`, the `Examples/` theorems;
- definitions in `notes/formal-spec.md` §2–§5.

When proposing a definition, also give **sanity tests** that would fail if it
were vacuous or trivial: for example, `X′ = 1` in `K(X)`, `c′ = 0` for
constants, some element that is *not* a constant, `t′ = -2 * X * t` for the
Gaussian monomial. Prove these in `Test/` alongside the definition. Never test
only against the zero derivation.

## Lean conventions

- Differential fields use Mathlib's `Differential` (a `Derivation ℤ R R`) and
  the `′` notation (`open scoped Differential`). **Never** use
  `Derivation K K K` as the derivation of `K`: it is `K`-linear, which forces
  it to be zero.
- Write `Differential.logDeriv` (or `open Differential`). Plain `logDeriv`
  under only `open scoped Differential` resolves to the calculus `logDeriv`.
  Likewise never use `deriv` for the differential-field derivative; it is the
  real-analysis one.
- `structure … : Prop` cannot have data fields. Structures carrying data
  (towers, monomial descriptions) are `Type`-valued; use `Nonempty` for
  existence.
- Build on Mathlib's Liouville development
  (`Mathlib/FieldTheory/Differential/Liouville.lean`): `IsLiouville` (a
  descent property, coefficients in the base field), `IsLiouville.trans`
  (needs `ContainConstants`), `isLiouville_of_finiteDimensional`. Extend it;
  don't write a parallel theory.
- Mathlib has no derivation on `RatFunc`, `FractionRing`, or localizations;
  the project builds this (`Risch/Rational/Derivation.lean`).
- Executable code and specifications are separate: computable `def`s with
  proofs relating them to Mathlib's noncomputable objects.

## Mathematical sources

Papers are in `sources/` (manifest: `sources/SOURCES.md`), with reading order
in `bibliography/README.md`. When formalizing a paper lemma, read the actual
PDF, cite page and proposition numbers, and add a row to `notes/lemma-map.md`
(paper reference → Lean name → status). Bronstein's *Symbolic Integration I*
is **not** in `sources/`: don't cite it from memory as if verified; mark such
citations "unverified." Citations use the printed page numbers of the edition 
listed in SOURCES.md, never PDF page indices.


## Open issues (from audit, 2026-10-29)

Need human decisions:

- **Liouville statement.** Align with Mathlib: Rosenlicht form (extensions
  with the same constants, coefficients in the base field), headline examples
  over `C(X)` with `C` algebraically closed. Spec §3.2 currently misattributes
  the algebraically-closed form to Rosenlicht (it's Risch's strong Liouville
  theorem / Bronstein Thm 4).
- **Global `Differential (RatFunc K)` instance** (`Derivation.lean:122`)
  ignores any derivation on `K`; it will be wrong for `K(t)` over a
  differential field in Phase 2. Make it a `def`/local instance or restrict
  its domain.
- **Monomial / tower definitions** (PLAN §4.2–4.3): make them `Type`-valued;
  define a monomial as transcendental with no new constants (Risch 1969
  p.168); the derivative criteria (`D(t) ∉ D(K)`; Risch Prop. 1.2 for the
  exponential case) become lemmas.
- **`HasElementaryIntegral`** must quantify over all elementary extensions
  (including algebraic steps), not only transcendental towers; restrict the
  algorithm's *inputs*, not the definition.
- **`sin x / x` scope:** hypertangent monomial `tan(x/2)` over `ℚ(x)`
  (Bronstein tutorial Ex. 13) or `exp(ix)` over `ℚ(i)(x)`.

Mechanical (no sign-off needed):

- `scripts/check_axioms.sh` only greps `sorryAx`; `Test/Axioms.lean` covers
  3 of 19 declarations.
- `notes/lemma-map.md` lists nonexistent names (`Polynomial.squarefree`,
  `FractionRing.lift`, `Polynomial.partialFractions`, `Derivation.comp`) and
  several wrong citations.
- Citation fixes in `formal-spec.md` (§0, §3.2, §6.1–6.3) and PLAN §4.7.
- PLAN Phase 0: lint and formal-spec boxes are checked but not done.
- `SOURCES.md`: Xu 2021 is listed both as archived and as paywalled.
