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
python3 scripts/check_lemma_map.py  # every `proved` lemma-map row names audited declarations
scripts/fullsuite.sh                # full local suite (JOBS=N for the parallel test phase)
python3 scripts/run_tests.py        # just the Test/*.lean files: parallel, then timing-sensitive ones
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
   Creating the task's branch (in its own worktree, rule 13) is the first
   action of every task, before any edit.
8. Scratch files go in ~/scratch, not /tmp (/tmp is a tmpfs on the main
   machine too, so it counts against memory). The machine is shared with
   other users' jobs: memory limits are per job or relative to MemTotal,
   never an absolute system-wide figure.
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
    **Any output that cites or depends on a sub-problem** (certificates,
    `unknown` reasons, cited questions) must use sub-problems **computed
    by the run from `f`**, never chosen. Its statements must say so:
    the driver's body equations fix where each cited sub-problem comes
    from (ADR 0005 P11.14–P11.15; review 3's fakes cited chosen
    questions and satisfied every weaker statement).
10. Independent review sessions change no repo files. They work in
    ~/scratch/review-<topic>/ and write their final report to
    REPORT.md there, as well as printing it. The main session then
    copies the report verbatim into notes/reviews/, adding how each
    finding was resolved.
11. Never use pkill or killall with a pattern. Kill processes only by
    PID, and only processes this session started: this machine is shared
    (an Ollama server and another user's Lean jobs run here), and a loose
    pattern has already matched this session's own shell twice.
12. **CI is checked, not waited for.** After pushing to `main`, note the
    CI run ID (`gh run list --branch main --limit 3`) and continue with
    the next task immediately. Check pending runs with `gh` at the next
    natural stop point (a sign-off, or the end of a task). If a run
    failed, stop and report it before anything else; otherwise list the
    results in the report. Documentation-only pushes start no run
    (`.github/workflows/ci.yml`, `paths`). The read-only token cannot use
    `gh run watch` (HTTP 403 on annotations); use
    `gh run view <id> --json status,conclusion`.
13. **One session per checkout.** Several sessions work on this machine at
    once, and a branch switch in a shared checkout silently redirects
    another session's commits (2026-11-05). So:
    - branch work happens in a worktree under `~/scratch`
      (`git worktree add ~/scratch/wt-<topic> -b <branch> origin/main`);
      symlink `.lake/packages` from the shared checkout to avoid a
      Mathlib rebuild;
    - the shared checkout `/home/claude/risch` stays on `main`: never
      `git switch` there. Move refs with `git branch -f`;
    - merge to `main` from a detached worktree
      (`git worktree add --detach ~/scratch/wt-merge origin/main`, merge,
      `git push origin HEAD:main`);
    - run `git worktree list` (and `git rev-parse --abbrev-ref HEAD`)
      before switching or committing.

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

### Pre-sign-off checklist

Run this on every draft before asking for sign-off or an independent
review, and include the results in the ADR:

1. **Rule 9c table.** List every input of every stage and checker and
   classify it as a witness or as problem data computed from `f`. No
   problem data may be supplied.
2. **Degenerate settings.** Try each statement in characteristic `p`,
   with the zero derivation, with zero or constant inputs, and with
   repeated factors, and with **degenerate witnesses** too: zero,
   constant or trivial witness data (a zero common multiple, a zero
   special part, a zero log-derivative witness, an empty answer).
   Add the needed hypotheses. Back every degenerate
   row with a **machine-checked test** where one is feasible (Lean or
   `#guard`), not only a stated reason: a reason alone is how a wrong
   row slips through (P8 review 2: "`a = b = 0` in SPDE" was argued safe
   and was not).
   Item 2 also covers inputs outside the call-site shape: when a
   statement is more general than its uses (e.g. arbitrary a, B where
   callers pass a remainder mod d), test it on inputs that violate the
   call-site invariants. Either the generality holds, or the statement
   needs the invariant as a hypothesis.
3. **Honest-input controls.** For every "no" or reject exit, a test
   with an ordinary or solvable input showing it is *not* rejected
   (e.g. `Dy = −1/x²` must not reach reject).
4. **No unstated signatures.** Every stage has a stated lemma; nothing
   is signed off on prose alone.
5. **Path coverage.** Trace the top-level algorithm on the exit's
   target class (e.g. IntegratePrimitive on log towers) and confirm
   that every branch it can take lands in a stated stage of this task
   or an explicitly assigned later one. Include at least one end-to-end
   path test on a real example of the exit's target class: the example
   must actually flow through every stage, not just have each branch
   land in a stated stage.
6. **Stand-ins are temporary.** A path test may hand-supply a stage's
   output (instead of computing it) only temporarily. Record each
   stand-in in the ADR, and re-run the test with the computed output
   before signing off that stage's completeness.
7. **Failure-site table.** Every row of the ADR's failure-site table
   names, in its "excluded by" cell, at least one lemma declared in the
   draft file, and every Lean name it cites exists (draft or `Risch/`).
   Run `python3 scripts/check_failure_sites.py <ADR> --section "<status
   heading>" --draft <draft.lean>` and include its output (P10c review
   H-1: three rows were folded into one lemma and signed off on prose).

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


## Open issues (updated 2026-11-03)

Pointers only; the ADRs hold the decisions.

- **Phases 1–2: done.** ADR 0002 (base field, Liouville statement, `sin x / x`), ADR 0003
  (Phase 1; the `Algebra ℚ`/`Algebra ℤ` diamonds, `notes/mathlib-diamond.md`), ADR 0004
  (Phase 2: H1–H8, H6c). Not done: the paper draft, optional T16.
- **Phase 3: ADR 0005**, accepted. Signed off: S10–S15, S17, S23 (P4), S24 (P5), the headline
  statements. Local `letI` inside proofs is allowed; the no-new-instance rule concerns global
  instances. Status per task in its "P… status" sections.
  - P5: `residue_criterion` takes `ConstantsAlgClosed` (decision A); the `li` example is
    signed off ("P5 status").
  - P7: hybrid route after the exit; route R deferred ("P7 status").
  - P7.5: negatives are proved about the reference run, the stages pass witnesses (rule 9c),
    and certificates move to a post-exit milestone (§8–9). The `unknown` guarantee uses the
    element form, and the heuristic decides only by an `n = 1` solution or a verified "no"
    (§10–11). Two machine-checked controls are in `Test/UnknownIffControl.lean` (§10, §12).
  - P8: signed off (S25–S27, `Outcome.Sound`/`SoundBounded`, the split SPDE lemmas) and done
    ("P8 status"; `Risch/Rde/`). The agreement lemmas of the executable twins are deferred to
    P10.
  - P9: option 1 (limited integration, monic witnesses, invariant `b_final = 0`) signed off and
    implemented ("P9 status"). Level 0 uses `paramLiouvillian` with `η₀ = 1` (confirmed 2026-11-03);
    off-path stages and P9b move to P11. P10 discharges only the spanning hypothesis (row 7).
  - P10: design reviewed (`notes/reviews/2026-11-03-p10.md`) and revised ("P10 design",
    P10.6–P10.10): split into P10a/b/c, tag `v0.4-sound` after P10b; row 7 is on `Lvl` with round
    agreement (P10b); Q3 recommends (b′). L-5 disputed (P10.9; no paper note). **P10a signed off
    and done** ("P10a status"; array-based `solve` added; `ipp_next` without `hm`). P10b's
    statements signed off (Appendix H v5) and implemented ("P10b status"): every statement proved,
    `risch` and `risch_sound` proved. Reviewed (`notes/reviews/2026-11-03-v04.md`, "v0.4 review"):
    S17's `UnknownReason.parametricLogDeriv` now cites an exp-step index `j`, `α : Lvl j`, optional
    `n₀` (spec `risch_unknown_sound` in P11); irregular-tower wrong `notElementary` kept as a P7
    test (`Test/IrregularTower.lean`). Tagged `v0.4-sound`. **P10c:** F-1 signed off and implemented
    (ConstantSystem on the LinearConstraints rows; "P10c status 1"); `∫ log(log x)` answers
    `notElementary`; profile and O1–O4 in "P10c status 1–2". O1 dropped; O3, O4 implemented and
    merged ("P10c status 4"); the acceptance test (37 s interpreted) is signed off as complete,
    and the slow checks are back in `Test/` (`lake exe slowtests` is an opt-in tool, not in CI;
    "P10c status 5"). Part 2 (totality, the (b′) producer) signed off ("P10c status 7",
    Appendix I v2; two statements revised by the lead, "P10c status 9"). **P10c done** ("P10c
    status 10"): all of Appendix I v2 and the headlines `risch_ne_unknown_of_logTower`,
    `risch_correct_logTower` are proved. Next: P11 (exp towers, `risch_unknown_spec`).
    `v0.5-total` tagged (CI green). `FastResultant` (lawful class, lead's decision 1) is merged
    ("P10c status 13"); the `dynGcd` fast path with a checked fallback is merged ("P10c status 14").
    **P11:** split, U2, S17 list, `risch` change and `rde_baseChange` signed off (P11.13); the
    `unknown` iff is task P11-iff (PLAN). Third review (P11.14): provenance statements P2/P3 need
    sign-off before the drivers (signed off, P11.15). **P11a started** ("P11a status 1"): provenance
    definitions, executable specialDenomExp/boundExp/CancelExp/intExp/cancelExpZero with proved
    agreement. **P11a status 2:** all eleven stage lemmas proved; P8 stages at an exp level; the
    j = 0 decision; the exp step; `rdeX`/`runU`/`rischU` with P1 proved and P2/P3 by definition.
    **P11a status 3:** log-level RDEs below an exp step (`rdeLog`, P9b `logDerivX`), the exp
    fuzz set (`scripts/fuzz_exp.py`), Lemma 7.3.1 (`expLogDerivX`; `undecided` only at p.253's
    failed exit at an exp top). **P11a status 4:** the oracles' answers proved
    (`logDerivX_correct`, `expLogDerivX_correct` incl. the extended descent, `expLogDerivX_zero`;
    `Risch/Exp/Spec/Oracle*.lean`); `expLogDerivX_base_decided` revised (+`hb`, counterexample
    `Test/BaseDecidedCex.lean`). **P11a status 5–6:** item 3 done (stages, exp step,
    `rde_baseChange`, `rdeX_*`, `derivX_spec`, `runU_*`; `boundPrim_sound` revised (+`CharZero`);
    three code defects fixed); item 4 done (`risch` = `runU`, `UnknownReason` cites a list,
    headlines reproved, `risch_unknown_sound`; switch table in the ADR). **P11-iff status 1:** signed off (global form) and proved
    (`risch_unknown_iff`, `runUWith_decided`, `risch_cited_undecided`; driver refactored, `runU =
    runUWith expFam` by `rfl`); `cancelPrimStage_ne_reject` revised; the real `unknown` `∫ e^{b₀}`
    settled (not elementary, `Test/UnknownIffExample.lean`). **P11-iff status 2:** (a) A1 (`PLDQ.inst`)
    and the local corollary (`risch_unknown_local_iff`, `_imp`) proved; (b) as signed off; pre-exit
    decision (c), Ch. 9 next after the exit (PLAN). **P11a complete**; reviewed (`notes/reviews/2026-11-05-p11a.md`, "P11a review" in the
    ADR: cheap oracle candidates (M-1), P14 slow inputs (M-2), `PLDQ.Good` checklist (L-2), signed off). Reference optimization stopped after (B) ("P10c status 16"; large inputs: P14).

Need human decisions:

- **`formal-spec.md` §7, still open:** Q5 (field vs function statements),
  Q6 (certificate format beyond rational integration).
