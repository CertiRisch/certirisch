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
python3 scripts/check_imports.py    # every Risch/*.lean imported from Risch.lean
```

Every `.lean` file under `Risch/` must be imported (directly or transitively)
from `Risch.lean`, so `lake build` and CI cover it.

The Lean toolchain, Mathlib and CompPoly are pinned (`lean-toolchain`,
`lakefile.toml`, `lake-manifest.json`; currently Mathlib v4.35.0 and CompPoly
`9be21b0`). Never run `lake update` or change these files unless the human
explicitly asks. CompPoly pins Mathlib itself, so a Mathlib bump needs a
matching, re-audited CompPoly commit (ADR 0003 §2).

## Hard rules

1. **No invented names.** Before using any Mathlib lemma or definition,
   confirm it exists on the pinned version with `#check` or loogle. This
   applies to docs too: `notes/lemma-map.md` may mark something `mathlib` only
   with a name you have `#check`ed.
2. **No `sorry` on `main`.** Scratch work with `sorry` stays on a branch and is
   never reported as done.
3. **Axiom policy.** Declarations in `Risch/` may depend only on `propext`,
   `Classical.choice`, and `Quot.sound`. Anything else fails CI, including
   `sorryAx` and the axiom `native_decide` adds (on this toolchain, Lean
   4.35, an auxiliary axiom named `<decl>._native.native_decide.ax_…`, not
   `Lean.ofReduceBool`), unless the human has whitelisted that specific use.
4. **Small commits.** One definition or one theorem per commit, with a message
   saying what was proved and what was not.
5. **Report honestly.** Never mark a checkbox in `PLAN.md` done unless you ran
   the check that proves it. When summarizing work, say exactly which commands
   you ran and what they output.
6. **Respect read-only requests.** When asked for an audit or review, change
   no files. When asked for specific fixes, change only those; list anything
   else you notice instead of fixing it.
7. **Keep git clean.** New files you create get committed with the work that
   uses them. Don't leave work untracked. Push every branch to `origin` as
   soon as it has commits (backup), not only after merging.
   `git switch -c <branch>` is the first action of every task, before any
   edit.
8. Scratch files go in ~/scratch, not /tmp (/tmp is RAM-backed on this
   server and counts against memory).
9. Every validation step (checker, cross-check script, test harness)
   must include negative controls: deliberately wrong inputs that it
   is shown to reject.
9b. A checker's negative controls must include **adversarial
    forgeries**, not only perturbations of an honest certificate: inputs
    built to satisfy as many of the checked conditions as possible while
    the claim is false (degenerate data such as zero denominators or zero
    scale factors, evidence moved outside the range a check reads,
    non-canonical encodings such as trailing zeros). Each forgery found
    becomes a permanent test.
9c. **Witnesses, not instances.** Certificates and the inputs of algorithm
    stages carry only witnesses: solutions, Bézout and inconsistency
    vectors, checked oracle answers. They never carry problem instances.
    Checkers (and stages) compute every sub-problem from `f` and the
    witnesses, and each stage's soundness lemma holds for **any** witness
    that passes its checks (ADR 0005 §8; both P7.5 reviews found forgeries
    through author-chosen sub-instances).
10. Independent review sessions change no repo files. They work in
    ~/scratch/review-<topic>/ and write their final report to
    REPORT.md there, as well as printing it. The main session then
    copies the report verbatim into notes/reviews/, adding how each
    finding was resolved.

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
- any new definition that a headline statement (or a statement signed off in
  an ADR) depends on, **in any directory** (e.g. `IsNormalPoly`,
  `IsSimpleElt` in `Risch/Monomial/Hermite.lean`, signed off as ADR 0005 S23).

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
- `Risch.RatFn`'s `=` is **representational** equality (`1/2 ≠ 2/4`).
  Checkers and soundness statements compare `RatFn` values with
  `RatFn.Equiv`, or with `=` only after `RatFn.normalize`, never with `=` on
  unnormalized data.
- Kernel-side checks (`decide +kernel`) must not compute gcds. Certificates
  carry Bézout coefficients and similar evidence, so the kernel only
  multiplies and compares (ADR 0003 §6).

## Mathematical sources

Papers are in `sources/` (manifest: `sources/SOURCES.md`), with reading order
in `bibliography/README.md`. When formalizing a paper lemma, read the actual
PDF, cite page and proposition numbers, and add a row to `notes/lemma-map.md`
(paper reference → Lean name → status). Bronstein's *Symbolic Integration I*
(2nd ed.) is in `sources/` as `bronstein-symbolic-integration-i.pdf`; its text
layer is OCR, so check garbled formulas against the page image. Don't cite
any source from memory as if verified; mark a citation you have not checked
against the PDF "unverified." Citations use the printed page numbers of the
edition listed in SOURCES.md, never PDF page indices.


## Open issues (updated 2026-10-30)

Resolved by `notes/decisions/0002-base-field.md`:
- the Liouville statement;
- the tower sketches;
- the scope of `HasElementaryIntegral`;
- the `sin x / x` encoding.

Resolved by `notes/decisions/0003-phase1-design.md` (accepted): Phase 1
design; the `Algebra ℚ (RatFunc ℚ)` diamond is handled by test policy (§4).
The separate `Algebra ℤ (RatFunc K)` diamond needs the scoped instance
`Risch.ratFuncIntAlgebra` (`notes/mathlib-diamond.md`).

Approved 2026-10-29 (independent review): scoped instances
`Risch.instDifferentialRat` (`Differential ℚ := ⟨0⟩`) and
`Risch.instFactRatDerivZero`; `IsLogPart`, `rationalLogPart`,
`logResultant`; the Phase 1 exit criterion is now
`integrateRational_integral_iff` (ADR 0003 §5), with Bronstein Thm
2.4.1(i) moved to Phase 2 (task 12).

Accepted 2026-10-30: ADR 0004 (Phase 2 design: `monomialDerivation`, the
model `MonomialExt K η`, predicates S3–S9, statements H1–H8 and H6c,
tasks T0–T16, milestone `v0.2` after T12). It closes formal-spec §7 Q3
(towers are `IntermediateField`s inside `L`). The `Algebra ℚ` diamond on
`MonomialExt` is accepted by test policy, like ADR 0003 §4
(`notes/mathlib-diamond.md`); no Phase 2 statement mentions `algebraMap ℚ`.

Phase 2 done 2026-10-30 (T0–T15; `v0.2` after T12, `v0.3` after T15;
reviews in `notes/reviews/`): H1–H8, H6′ and the README headline H6c are
proved; S8, S9 defined as signed off. Not done: the paper draft in the
`PLAN.md` exit; optional T16 (`exp(x)/x`, `sin x / x`, task 12).

Accepted 2026-10-30: ADR 0005 (Phase 3 design: transcendental Risch on
exp/log towers; tasks P0–P13, P7.5, R1). Signed off: S10–S15, S17 and the
headline statements. S16 (negative certificates) and the `unknown` evidence
chain are pending task P7.5. Totality is claimed for log towers only; the
exit takes `IsRegularTower` as a hypothesis (the tower check P7 comes
after). Local `letI` instances inside proofs are allowed; the no-new-instance
rule concerns global instances.

Decided 2026-11-02 (ADR 0005 P7.5 §9): the exit is proved directly about
the reference algorithm (`notElementary` carries no certificate); P8–P11
stages are witness-passing (rule 9c); `checkNonElem_sound` and
kernel-checked negatives move to a post-exit certificate milestone.

Need human decisions:

- **`formal-spec.md` §7, still open:** Q5 (field vs function statements),
  Q6 (certificate format beyond rational integration).
