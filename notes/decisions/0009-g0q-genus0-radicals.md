# ADR 0009: G0-Q, genus-0 radicals by a checked rational parametrization

**Date:** 2026-11-08
**Status:** **Accepted: signed off by the lead, 2026-11-08, as at `7038316` (draft v3).** No library
change in this ADR; the build starts with S1.
- **Signed off:**
  - definitions D1–D7, with v3's `checkSrc`, `XYExpr` without `genBound`, and the `Scaled`
    instances with their explicit hypotheses;
  - statements G1–G12 and G4a;
  - the three refusal reasons;
  - front-end rules 1–3 with the residual-risk table;
  - the per-entry corpus expectations (T4);
  - stages S1–S5 and S2b, with their timeboxes and stop triggers;
  - the recorded follow-ups: align `XYExpr` with ADR 0008's `Expr` after both are signed off; the
    substitution lemma gets its own ADR after S5.
- **Build order (lead, 2026-11-08):** S1, then S2 (the main risk; report at its timebox or stop
  trigger, whichever comes first). Each stage merges through the local-CI gate.
- **Amendment (lead, 2026-11-09): G1b drops `[IsAlgClosed C]`.** The proof does not use it (S2's
  side observation), and dropping it only strengthens the statement: `Yⁿ − a` is irreducible over
  `C(x)` for every field `C` of characteristic 0. Appendix A keeps the text as signed off at
  `7038316`; the amended text is in `Risch/G0/Param.lean` and checked by `Test/G0Param.lean`.
- **Build order (lead, 2026-11-09):** S1 and S2 approved. Continue through S2b, S4, S3 and S5 in
  that order without stopping between stages, each merged through the gate; report at the end, at
  any stop trigger, or at any timebox.
- **Follow-up (lead, 2026-11-10): `integral`'s meaning at `m = 0` is vacuous** (every element of
  `C(s)` has an elementary integral). Proposed: the certificate's identity, read through the
  realization. Recorded as ADR 0010's F3 (which covers this ADR) and ADR 0012's F1; not changed.
  **Amendment F3 drafted** (2026-11-10, for the lead's review): ADR 0010, "Amendment F3"; it
  amends this ADR's D6 and G3 (and adds G3′) together with ADR 0010's E6 and J3s.

## Build log

- **S1 (2026-11-08): done**, branch `g0q-s1`. `Risch/G0/Scaled.lean` (253 lines: D7 as signed
  off, about 60 of them; the tower transport; G2) and `Test/G0Scaled.lean` (58 lines). Estimate
  200–600 lines, timebox 2 days: well inside both. T1 did not fire: nothing under
  `Risch/DifferentialAlgebra/` changed.
  - **D7** is the signed-off text, verbatim from Appendix A.
  - **G2** (`hasElementaryIntegral_scale_iff`) is proved, on standard axioms, from a general
    transport (`hasElementaryIntegral_transport`). A ring isomorphism `e : F ≃+* F'` under which
    `F'`'s derivation is `e ∘ (w·D) ∘ e⁻¹` carries elementary integrals of `f` to those of
    `e (w·f)`. The extension `M` becomes `Scaled M w`, and each `IsElementaryOver` disjunct is
    carried across (`adjoin_image`, `IsElementaryOver.transport`, `ElementaryTower.transport`).
    The converse is the same lemma with `e = val` and the scale factor `of w⁻¹`.
  - **Checks:**
    - `Test/G0Scaled.lean` checks G2 against its signed-off text, with D7's six sanity guards and
      the pinned misuse type error;
    - its negative controls fail: G2's statement without `w ≠ 0`, or with `of f` for
      `of (w * f)`; a flipped sanity guard;
    - `scripts/check_axioms.sh`: passed (5,923 declarations, 33 in `Risch.G0`);
    - `scripts/check_imports.py`, `scripts/check_lemma_map.py`: passed.
- **S2 (2026-11-09): done**, branch `g0q-s2` (stacked on `g0q-s1`). Estimate 600–1,800 lines,
  timebox 4 days, of which the transfer 2 days or 800 lines (T2). Both are well inside: T2 did not
  fire, and no statement turned out false (T3).
  - **D1–D6:** `Risch/G0/Defs.lean`, verbatim from Appendix A (checked by script).
  - **The signed-off tests:** `Test/G0Checks.lean`, 66 guards (Appendix B without D7's, which are
    in `Test/G0Scaled.lean`). Brought forward from S4 so the checkers are covered from the start.
  - **The transfer:** `Risch/G0/Subst.lean`, 115 lines.
    - `substRF u` is `x ↦ u` on `k(x)` (`RatFunc.liftAlgHom` of `aeval u`).
    - `toR0_subst`: the executable `subst X g` equals `substRF (toR0 X) (toR0 g)` when
      `degX X ≥ 1`.
    - `degX_eq`: `degX` is Mathlib's degree.
  - **G1, G1b, G8:** `Risch/G0/Param.lean`, 424 lines, all proved on standard axioms, no `sorry`.
    - **The core, over any field `k`:** `IsParam`, a checked certificate in Mathlib's terms.
    - `IsParam.irreducible`: `[k(t) : k(u)] = n` by `RatFunc.finrank_eq_max_natDegree`; the
      coordinate gives `k(u)(v) = k(t)`; so `Yⁿ − σA` is `v`'s minimal polynomial.
    - `IsParam.equiv`: `k(x)[y]/(yⁿ − A) ≃+* k(t)`. Its surjectivity uses
      `subfield_eq_top_of_C_X`.
    - `IsParam.unique` (G8's core): `ψ₂ ∘ ψ₁⁻¹` fixes the constants and `t`.
    - `IsParam.realize` (G1's core): in any field `L`, `ev` and `ρ` agree after the isomorphism.
    - `IsParam.map`: base change of the constants, for G1b over `C`.
    - G1's `X′(t)·t′ = 1` comes from a chain rule on level 0 (`deriv_eq_of_adjoin`,
      `Lvl.adjoin_gens`).
  - **A side observation:** G1b's proof does not use `IsAlgClosed C`. The statement keeps its
    signed-off hypotheses.
  - **Checks:**
    - `Test/G0Param.lean` checks G1, G1b and G8 against their signed-off texts. Its negative
      controls (four perturbed statements) all fail: G1 with `c.Y` for `c.X`; G1 without the
      factor `w`; G1b without `IsAlgClosed C`; G8 with one hypothesis.
    - `check_axioms.sh`: passed (6,214 declarations, 324 in `Risch.G0`).
    - `check_imports.py`, `check_lemma_map.py`: passed.
    - `Test/G0Scaled.lean`, `Test/G0Checks.lean`, `Test/G0Param.lean`: pass.
- **G1b amended (2026-11-09):** `[IsAlgClosed C]` dropped (lead's sign-off). The proof is
  unchanged. `Test/G0Param.lean` checks the amended text; its negative control is now the old
  text (with `[IsAlgClosed C]`), which fails to match.
- **S2b (2026-11-09): done**, branch `g0q-s2b`. Estimate 400–1,200 lines, timebox 3 days (T2b):
  well inside both, in under a day. No statement turned out false (T3).
  - `Risch/G0/Source.lean`, 98 lines.
    - **G11** `toT_sound`: induction on the expression. `x` and `y` by G1; `gen i` by
      `genAt_eq_some` (`genAt` names the generator `genVal` evaluates); the field operations
      since `ρ` is a ring hom. `toT` refuses to invert `0`, so `map_inv₀` applies.
    - **G12** `checkSrc_sound`: from `checkSrc`'s three clauses, with `all_zip_zipIdx` (a check
      over `(l.zip l').zipIdx` reading only the pair applies at each common index).
  - **Checks:**
    - `Test/G0Source.lean` checks G11 and G12 against their signed-off texts. Its negative
      controls (four perturbed statements) all fail: G11 with `srcVal .x` for `srcVal e`; G11
      without `hc`; G12 without `hs`; G12 with `p.1 ≠ s.kind`.
    - `check_axioms.sh`: passed (6,240 declarations, 350 lines naming `Risch.G0`).
    - `check_imports.py`, `check_lemma_map.py`: passed.
    - `Test/G0Checks.lean`, `Test/G0Scaled.lean`, `Test/G0Param.lean`, `Test/G0Source.lean`: pass.
- **S4 (2026-11-09): done**, branch `g0q-s2b` (S2b held: see "Merges"). Estimate 500–1,500 lines,
  timebox 4 days: 541 lines of Lean in under a day. No statement turned out false (T3); T6 did not
  fire (`main` unchanged since S2's merge).
  - `Risch/G0/Realize.lean` (169 lines). Two facts about any v1 tower `T` and ring hom
    `ρ : Lvl k →+* L`, by induction on the tower with `Risch.deriv_eq_of_adjoin` and
    `Lvl.adjoin_gens` at each level:
    - `deriv_of_steps`: if `(ρ x)′ = 1` and each generator satisfies its step's equation
      (`StepHolds`, with the stored argument), then `ρ ∘ T.D = D ∘ ρ`;
    - `steps_of_deriv`: the converse.
  - `Risch/G0/Answer.lean` (234 lines).
    - **G4a** `OrigRealization.toRealization`: `ρ` followed by `Scaled.of`. Its derivation by
      `deriv_of_steps` in `Scaled L w`: `x` by G1, each generator by the source step equation and
      G12, scaled (`StepHolds.scale`). `const`, `constants`, `gen` carried through `Scaled`
      (`w ≠ 0` by G1). `CharZero (Scaled L w)` is a local `have` inside the proof, not an
      instance (D7's no-diamond note stands). **G4a′** `toRealization_ρ` is `rfl`.
    - **G4** `rischG0_answer_iff`: `ρ(gOf) = w · srcVal f` (G12), then G2.
    - **G3** `rischG0_sound`, **G3b** `rischG0_unknown_sound`, **G6** `rischG0_ne_internal`:
      v1's `risch_sound`, `risch_unknown_sound`, `risch_ne_internal`,
      `risch_ne_unknown_of_logTower` in `toRealization`, through G4 and G7.
    - **G7** `rischG0Core_answer`, **G9** `rischG0_refused_iff`: from the definition.
  - `Risch/G0/Exists.lean` (138 lines).
    - **G5** `exists_origRealization`: v1's realization `ρ′` in `L′` (`exists_realization`), and
      `L := Scaled L′ W⁻¹` with `W = ρ′(X′(t))`. `W ≠ 0`: if `X′ = 0`, regularity makes `X`
      rational, against `degX X = n ≥ 1` (`D_X_ne_zero`). `ev` is `ρ′ ∘ (x ↦ X)`
      (`substHom`, `subst X` as a ring hom via `toR0_subst`). `steps` from `steps_of_deriv`,
      `checkSrc` and `toT_eval` (G11's induction for any ring hom, factored out of `toT_sound`).
    - **G10** `rischG0_correct_logTower`: G5, G3, G6. `hp` is in the signed-off statement and
      unused by the proof (its unused-variable lint is silenced, the binder name kept).
  - New helper definitions (`StepHolds`, `Scaled.toS`, `substHom`) appear in no signed-off
    statement.
  - **The tests:** the signed-off tests, with the four "KEEP in Test/" guards, have been in
    `Test/G0Checks.lean` since S2.
  - **Checks:**
    - `Test/G0Answer.lean` checks all ten S4 statements (G4a's type, G4a′, G4, G3, G3b, G5, G6,
      G7, G9, G10) against their signed-off texts. Its eight negative controls (perturbed
      statements) all fail: G4a unscaled; G4 with `inp.f` for `gOf`; G5 and G10 without `hreg`;
      G6 without the log-tower hypothesis; G7 with `prod inp = none`; G9 with a swapped check;
      G3b with `HasElementaryIntegral` for the any-constants version.
    - `check_axioms.sh`: passed (6,296 declarations; every S4 statement on `propext`,
      `Classical.choice`, `Quot.sound`).
    - `check_imports.py`, `check_lemma_map.py`: passed.
    - `Test/G0Checks.lean`, `G0Scaled`, `G0Param`, `G0Source`, `G0Answer`: pass.
- **Merges (lead, 2026-11-09):** each merge waits until conj's option 2 (`origin/o2-hensel`) has
  landed on `main`. At S2b's end it had not, so S2b and S4 continue on one branch.
- **S3 (2026-11-09): done**, same branch. Estimate Python 400–1,000 lines, timebox 3 days: 651
  lines (`scripts/g0q_frontend.py`) and 186 of tests, in under a day.
  - **Unevaluated input (lead, 2026-11-09).** The front end parses the user's text with
    `evaluate=False`. Rule 1 applies to that tree, and it is the cross-check's reference,
    evaluated node by node with mpmath (principal branches, 40 digits). Before this, SymPy's
    construction-time rewriting decided two test inputs: `(2x)^(1/3)` (split into
    `2^(1/3)·x^(1/3)`, so refused as two radicands) and `√x·x^(1/3)` (merged into `x^(5/6)`, so
    accepted). Now `(2x)^(1/3)` is one radical as written and translates (`y³ = 2x`), and
    `√x·x^(1/3)` is refused for two indices. Both stay as tests. SymPy's rewriting is recorded
    in the residual-risk table.
  - **Rule 1**, on the unevaluated tree: every radical subterm is a power with a constant,
    non-integer rational exponent. Bases must be structurally equal, with one index, and the
    radicand a rational function of `x`. Anything else (exp/log in a radicand, `2^x`, `sin`) is
    refused with a reason.
  - **Rule 2:** each exp/log subterm is a step. Its stored argument is its source argument
    written in `t` (SymPy's `cancel` only), and the stored integrand is likewise the source
    integrand in `t`.
  - **Parametrization:**
    - `n = 2`: the squarefree part of `p·q` (`a = p/q`) has degree 1, or degree 2 with a
      rational point (at ∞ if the leading coefficient is a square, else by a search over small
      rationals);
    - `n ≥ 3`: `a = c·sⁿ·u^r` with `u` linear or a ratio of linears, and `gcd(r, n) = 1`.

    Each result passes a Python mirror of `checkParam` before emission; Lean checks again.
  - **Rule 3:** seeded random points, 4 on `x > 0`, 4 on `x < 0`, 4 complex. At least 8 must be
    usable. The integrand and each step argument are compared with the input.
  - **`scripts/test_g0q_frontend.py`: 56 checks, 0 failures.**
    - **Honest controls:** the 24 entries and six synthetic inputs.
    - **Refusals:** seven by rule 1, six by the parametrization.
    - **Appendix B's documented limits, all refused by the cross-check:** the `√(x³)` merge and
      the two-radicand merge (both signs each), the source-side dropped factor, and the
      source-side `log x = 3 log y` rewrite. Honest counterparts pass.
    - **A rewrite of the input** (`√(x³) ↦ x·√x`, SymPy's rewrite under `x > 0`) is refused
      against the input as written.
  - **Lean-level controls** are in `Test/G0Corpus.lean` (S5): a corrupted certificate (`Y`
    negated, `X` shifted) gives `certificateRejected`; R-log-468 with the stored step rewritten
    from `log(t³)` to `log t` gives `sourceMismatch`.
  - **Not in CI:** the Python tests need the SymPy venv. Adding them to CI would be a CI change,
    which needs sign-off. They are run by hand, like `make_expcorpus.py`'s self-test.
- **S5 (2026-11-09): done**, same branch. Timebox 2 days: under a day.
  - **The run.** `scripts/run_g0qcorpus.py --rubi ~/scratch/exit/rubi --write-test` runs the front
    end on all 124 entries of `corpus/explog_excluded.json`:
    - **24 translated**, exactly the signed-off 24;
    - **100 refused**, with reasons: 45 have no radical, 46 a radicand with exp or log, 6 two
      radicands, and 3 `2^x`, `10^x` or `sin`.

    The 24 ran through `rischG0With` in one Lean file in 39 s, with the front end's certificates
    as the producer.
  - **T4 did not fire.** Every answer equals its signed-off expected answer: 22 `integral`, and
    `notElementary` for R-log-225 and R-log-524. With `--rubi`, the expectations recomputed from
    Rubi's antiderivatives (`rubi_expected`) equal the table. The runner stops before writing on
    any difference, `unknown`, refusal of an expected entry, or translated entry outside the
    table.
  - **Rule 14 notes.** The 24 entries move from "excluded" (no v1 answer) to an answer. None is a
    flip between `integral` and `notElementary`, and v1's records (`corpus/explog*.json`) are
    unchanged. The new records are `corpus/g0q_results.json` and `corpus/G0Q_RESULTS.md`.
  - **Stand-ins (checklist item 6).** The four path tests with hand-supplied certificates
    (R-exp-345, R-log-468, R-log-524, R-log-225) now also run with the front end's computed
    certificate and stored problem, in `Test/G0Corpus.lean`, with the same answers.
  - **`Test/G0Corpus.lean`** (generated; 283 lines): one `#guard` per entry on its expected
    answer, plus S3's Lean-level controls. It compiles in about 40 s. Two mutants fail to
    compile: R-log-225 expected `integral`, and the rewritten-step control expected `integral`.
- **ADR 0009's stages are complete.** The recorded follow-ups stand: align `XYExpr` with ADR
  0008's `Expr`, and the substitution lemma's own ADR.
- **The front end's tests run by hand, not in CI (lead, 2026-11-09).** They need the SymPy
  environment, and CI is under the infrastructure freeze; CI already guards all 24 answers
  (`Test/G0Corpus.lean`). **Before merging any change to the front end**
  (`scripts/g0q_frontend.py`, or `scripts/run_g0qcorpus.py` and the files it generates), run
  `~/venvs/risch/bin/python -I scripts/test_g0q_frontend.py` on the branch, and **say in the
  merge's report** that it ran and what it printed (the failure count).

The text below is draft v3 as signed off.

- **Reviews:**
  - the author's self-review of v1, `notes/reviews/2026-11-08-adr9-self-review.md` (**not
    independent**), resolved in v2;
  - the **independent review** of v2, `notes/reviews/2026-11-08-adr9-v2.md`: no statement
    counterexample; R1–R8 resolved in v3 (table "Changes from draft v2").
- **No statement changed from v2.** The 16 statement texts (G1–G12 and G4a's signature) are
  byte-identical (Appendix C). Three definitions changed, as the review asked:
  - D3a: `checkSrc` loses its redundant `genBound` clause (R3);
  - D1a: `XYExpr.genBound` is removed with it;
  - D7: the `Algebra` instance states its hypotheses (R8).
- **The lead's answers to v2's questions** are recorded under "Lead's answers (2026-11-08)".
- **The Lean draft:** `~/scratch/adr9/v3/Draft.lean` (Appendix A, verbatim). Every headline proof
  is `sorry`, so it stays in scratch (CLAUDE.md rule 2). D7's instances are proved.
- **Its tests:** `~/scratch/adr9/v3/Tests.lean` (Appendix B, verbatim), compiled with the draft as
  `DraftTests.lean`: 72 `#guard`s and one `#guard_msgs`, all pass.
- **Branch:** `adr9-g0q`; v1 was `8af87db`, v2 `8bedd49`.
- **Scoping:** `notes/research/v2-scope.md` (§2, §6, and the lead's decisions in §7).

## Context

v2's first target is G0-Q (the lead's decision 1, 2026-11-08). G0-Q covers integrands in a
**genus-0 radical** `y`, `yⁿ = a(x)` with `a ∈ ℚ(x)`, possibly under an exp/log tower, where the
curve has a **parametrization over ℚ**, so that `ℚ(x, y) = ℚ(t)`. A checked change of variable
`x = X(t)` turns `∫ f dx` into `∫ f·X′(t) dt`, an ordinary v1 problem over `ℚ(t)`.

- Torsion never arises (`v2-scope.md` §2.2).
- Places, divisors, integral bases and number fields are not needed.
- **The proofs** use `risch` only through its signed-off statements (`risch_sound`,
  `risch_ne_internal`, `risch_unknown_sound`, `risch_ne_unknown_of_logTower`), the lemma
  `exists_realization`, and the definitions those statements use (T6 lists them). So the
  **proofs** can proceed in parallel with the conjecture K-plan. The tests' and the corpus run's
  **outcomes** are not independent of it: they depend on `risch`'s behaviour and speed (T6).

**The lead's decisions this draft implements (2026-11-08, `v2-scope.md` §7):**
- **(2)** Store the transformed tower with a checked parametrization certificate, and prove that
  the original integrand has an elementary integral iff the transformed one does. Algebraic tower
  steps are a stage-2 question.
- **(3)** A refusal answer is acceptable if it is clearly distinct from `unknown` and documented,
  like `invalidTower`.
- **(4)** The substitution lemma stays out unless it adds substantially (counts: "Corpus impact").
- **(5)** Number-field constants stay separate from residue arithmetic. Neither is used here.

**And the lead's instructions on the self-review (2026-11-08):** adopt its F1 fix (the source in
`x` and `y`, checked; no rewriting of step arguments; realizations stated in `x` and `y`; merge
only powers of one radicand), T4 against `rubi_expected`, `Scaled` as a structure with sanity
tests, `unknown` tested by a constructed result, T6 widened, and F6–F9 fixed.

## Scope

- **In:**
  - the radical input and its **source** in `x` and `y` (D1, D1a);
  - the certificate and the two checkers (D2, D3, D3a);
  - the run and the refusal answer (D5);
  - the meaning of answers, stated in `x` and `y` (D4, D6, D7);
  - the answer-correspondence theorem (G4) and the headlines G1–G12;
  - a Python front end that parametrizes corpus entries, translates them to source expressions,
    writes the stored problem and emits the certificate (S3);
  - the corpus run (S5).
- **Out:**
  - algebraic steps inside `Tower`;
  - radicals above an exp/log step;
  - several radicals (composita; the front end refuses them, D1a);
  - genus ≥ 1;
  - conics with no ℚ-point (number-field constants);
  - the `x`-free substitution lemma (decision 4; an option, below);
  - checked rewrites of step arguments (`log(t³) = 3 log t`): ADR 0008's territory; here a step
    is stored literally, and a relation between steps surfaces as `invalidTower`;
  - a Lean producer (the certificate comes with the input; the statements hold for every
    producer);
  - any change to `risch`.

## Decisions proposed

1. **The user's problem is stored as a source, in `x` and `y`, and the transformed problem is
   checked against it.**
   - **The source** (D1a) is the integrand and each tower step's argument, as expressions
     (`XYExpr`) in `x`, the radical `y`, the generators of earlier steps, rationals, `+ − ·`,
     inverse and natural powers. Exp and log are not expression nodes: each is a step, referred
     to by `gen i`.
   - **The stored transformed problem** is v1 data: a tower `T` and an integrand `f`, written in a
     coordinate `t = Σ cᵢ(x)·yⁱ` (`coord`), with v1's `Lvl.x 0` read as `t`. This is decision (2)'s
     "stored transformed tower".
   - **The source check** (`checkSrc`, D3a) computes each source expression in `t` (`toT`:
     `x ↦ X(t)`, `y ↦ Y(t)`, `gen i ↦ tᵢ`) and requires, step by step:
     - the same number of steps;
     - the same kind;
     - each step's source argument, written in `t`, **equals the stored argument** (only values
       are compared; which generators an expression names is not checked, review R3);
     - the integrand, written in `t`, equals the stored `f`;
     - no source inverse is of zero.
   - **No rewriting of step arguments.** `log x` with `x = t³` is stored as `log(t³)`, never as
     `3·log t`. Two logs that differ by a constant then give an irregular tower, and v1 answers
     `invalidTower` with the relation. Draft v1's R-log-468 test stored `log t` and dropped the
     constant. That input now gets `sourceMismatch` (a test).
   - **Why both the source and the stored problem:**
     - the source is what the statements speak about;
     - the stored problem is decision (2)'s form;
     - the check ties them together: **the stored problem is the source.** A bug that makes the
       front end's two outputs disagree is refused. Draft v1's dropped-factor example (`∫ eˣ/√x`
       stored without `/√x`, which answered `integral`) now gets `sourceMismatch`.
     - **It does not check the source itself** (review R1 b). The same dropped factor, or a log
       rewrite, made while *writing the source* is consistent and passes. The source, `n` and `a`
       are the untrusted front end's output. Front-end rule 1, S3's numerical cross-check and the
       residual-risk list ("What changes for users") cover that step.
   - **`coord` stays problem data** (rule 9c). If the coordinate came from the witness, the stored
     problem and `unknown`'s cited questions would depend on the witness. With `coord` fixed, the
     witness is unique (G8).
   - **`coord` is a front-end choice, and the cited questions depend on it** (review R2). `t = y`
     and `t = 2y` give different stored towers, so different `PLDQ`s. **Accepted reading of rule 9c
     (lead, 2026-11-08):** the sub-problems are computed by the run from the input `(…, coord, src)`.
     G3b holds for every `coord`: if no cited question holds, the integrand is not elementary. A
     canonical `coord` computed by the run would need a Lean producer, which is out of scope.
2. **The certificate is the inverse map** `x = X(t)`, `y = Y(t)` (D2). `checkParam` (D3) has four
   checks: `1 ≤ n`, `Yⁿ = a(X)`, `coord(X, Y) = t`, `deg X = n`, where
   `deg X = max(deg num, deg den)` of the reduced fraction. Together they give
   `[ℚ(t) : ℚ(X)] = n = deg(Yⁿ − a)` (`RatFunc.finrank_eq_max_natDegree`), hence:
   - irreducibility (G1b);
   - `ℚ(x)[y]/(yⁿ − a) ≅ ℚ(t)`;
   - `x = X(t)` and `y = Y(t)` in every realization (G1).

   Two clauses are shown to be load-bearing by forgeries that pass every check but one.
3. **Meaning in `x` and `y`** (D4). A realization is:
   - a differential field `L` with constants `C`;
   - `x` with `x′ = 1`, and `y` with `yⁿ = a(x)`;
   - generators `θᵢ` with `θᵢ′ = u′/u` (log) or `θᵢ′ = u′·θᵢ` (exp), where `u` is the step's
     **source** argument evaluated in `x`, `y` and earlier generators;
   - an embedding `ρ` of the problem's field with `t ↦ coord(x, y)`.

   **No derivative is stated in terms of `t`.** Draft v1's chain-rule field is now a consequence
   (G4a). Answers speak about the **source integrand evaluated in `x` and `y`** (D6).
4. **G4, the answer-correspondence theorem.** The source integrand has an elementary integral iff
   the transformed `f·X′(t)` does, in `Scaled L (X′(t))`. It follows from:
   - G12 (the stored problem is the source);
   - G1 (`X′(t)·t′ = 1`);
   - G2: scaling the derivation by a nonzero `w` preserves "has an elementary integral" when the
     integrand is multiplied by `w`.
5. **The run** (D5). `rischG0Core solve prod inp` takes the solver and the producer as parameters,
   and `rischG0With prod := rischG0Core risch prod`. The order:
   - no certificate → refusal `noCertificate`;
   - a certificate failing `checkParam` → refusal `certificateRejected`;
   - a stored problem that is not the source → refusal `sourceMismatch`;
   - otherwise `answer c hc hs (solve T (f·X′))`.

   The statements are about `rischG0With`, for **every** producer. G7 (pass-through) holds for
   every solver. The solver parameter exists so the `unknown` exit can be tested: no recorded input
   makes `risch` answer `unknown` (since ADR 0007), so a constructed solver supplies one.
6. **The refusal is a separate constructor of `G0Result`, not a `RischResult`.**
   - It has three reasons, and G9 states exactly when each occurs.
   - It claims nothing about the integrand: its `Holds` is `True`, like `unknown`'s.
   - `unknown` is different: a mathematical claim about cited questions (G3b).
   - It is documented like `invalidTower` ("What changes for users").
7. **`Scaled` is a one-field structure** (D7), not a type synonym. A `Scaled` value is never an
   `L`, so no statement can silently use `L`'s derivation on it. Draft v1's synonym allowed
   `((toScaled 2 t)′ : Lvl 0)`, which evaluated to `1`. The misuse is now a type error, pinned by a
   `#guard_msgs` test with a negative control. The instance's laws are proved in the draft.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| D1 | `G0Input` | `n`, `a : Lvl 0`, `coord`, `src : Source`, `m`, `T : Tower m`, `f : Lvl m` | the problem a headline speaks about |
| D1a | `XYExpr`, `StepKind`, `SrcStep`, `Source`, `XYExpr.eval` | the source in `x`, `y` and its value in a field | the headlines' integrand is `XYExpr.eval` of it |
| D2 | `ParamCert` | `X Y : Lvl 0` | witness format (rule 9c) |
| D3 | `checkParam`, with helpers `subst`, `degX`, `evalCoord`, `from0` | the four checks | certificate language (a checker) |
| D3a | `checkSrc`, `toT`, `genAt`, `argsTop` | the stored problem is the source in `t`, with no rewriting | a checker; it carries F1's guarantee |
| D4 | `OrigRealization`, `genVal`, `OrigRealization.srcVal`, `OrigRealization.w` | `ρ`, `ev`, `y`; `x_deriv`, `rad`, `coord`, `steps` (source equations), `const`, `constants`, `gen` | the meaning of the problem; headlines depend on it |
| D5 | `RefuseReason`, `G0Result`, `rischG0Core`, `rischG0With`, `gOf` | the answer type and the run | the answer type of a headline |
| D6 | `G0Result.Holds` | integral / notElementary about the source integrand; invalidTower; unknown / refused claim nothing | the meaning of answers |
| D7 | `Scaled` (a structure), its `Field` and **`Differential` instances**, `Scaled.ringEquiv`, `Scaled.instAlgebra` (`Algebra C (Scaled L w)` for `[Field C] [Field L] [Algebra C L]`, nothing else; no `CharZero (Scaled L w)` instance exists, so no `Algebra ℚ` diamond: checked by `#synth`) | `L` with `w·D` | **a `Differential` instance** (on its own structure; it never applies to `L`) |

**Sanity tests** (CLAUDE.md "When proposing a definition"; Appendix B):
- **D3:** eight honest certificates:
  - `y² = x`;
  - `y² = x² + 1` with `t = x + y`;
  - `y³ = x/(x − 1)`;
  - `y² = 3x + 5`;
  - `n = 1`;
  - the coordinate `t = 2y`;
  - `y = 0`;
  - a trailing zero in `coord`.
- **D3a:** every path input passes `checkSrc`. The forgeries are under "D3a" below.
- **D7:**
  - `t′ = 2` under `2·d/dt` (neither 1 nor 0);
  - `(t²)′ = 4t` scaled, against `2t` unscaled;
  - `3′ = 0`;
  - `t′ = t` for `w = t`;
  - the zero derivation for `w = 0` (why G2 needs `w ≠ 0`);
  - misuse as an `L` is a type error.
- **D4:** non-vacuity is G5, a statement. Building a realization is S4's work.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| G1 | `checkParam_sound` | a checked certificate gives, in every realization, `x = X(t)`, `y = Y(t)`, `X′(t)·t′ = 1` |
| G1b | `checkParam_irreducible` | a checked certificate makes `Yⁿ − a` irreducible over `C(x)`, for every algebraically closed `C` of characteristic 0 (**amended 2026-11-09:** every `C` of characteristic 0) |
| G11 | `toT_sound` | **the meaning lemma**: with a checked certificate, `ρ(toT e) = ⟦e⟧(x, y, θ)` in every realization |
| G12 | `checkSrc_sound` | with both checks, `ρ f` is the source integrand evaluated in `x`, `y`, and each stored step argument is its source argument |
| G2 | `hasElementaryIntegral_scale_iff` | generic: for `w ≠ 0`, `f` has an elementary integral in `F` iff `w·f` has one in `Scaled F w`; also with new constants |
| G4a | `OrigRealization.toRealization`, `toRealization_ρ` | with both checks, a realization is a v1 realization of `T` in `Scaled L w`, with the same embedding |
| **G4** | `rischG0_answer_iff` | **the answer correspondence:** the source integrand, evaluated in `x` and `y`, has an elementary integral iff the transformed `f·X′(t)` does in the transformed realization; with and without new constants |
| G3 | `rischG0_sound` | every answer holds in every realization, for every producer |
| G3b | `rischG0_unknown_sound` | if `unknown` cites questions (about the transformed problem) none of which holds, the source integrand is not elementary |
| G5 | `exists_origRealization` | non-vacuity: both checks and a regular tower give realizations over every algebraically closed `C` of characteristic 0 |
| G6 | `rischG0_ne_internal` | never `notYetImplemented` or `internalError`; never `unknown` on a log tower |
| G7 | `rischG0Core_answer` | pass-through: an answer is the solver's answer on `(T, gOf inp c)`, unchanged, and `c` is the producer's certificate; for every solver |
| G8 | `checkParam_unique` | two checked certificates are equal (rule 9c: the transformed sub-problem does not depend on the witness) |
| G9 | `rischG0_refused_iff` | `noCertificate` iff the producer returned none; `certificateRejected` iff its certificate fails `checkParam`; `sourceMismatch` iff it passes `checkParam` and fails `checkSrc` (no claim about the integrand) |
| G10 | `rischG0_correct_logTower` | log towers, combined: realizations exist, the answer holds in each, never `unknown` |

**Proof sketches** (*our reading*; S1, S2, S2b, S4):
- **G1, G1b, G8** (S2). Let `ψ : ℚ(x)[y] → ℚ(t)` send `x ↦ X`, `y ↦ Y`.
  - Its image contains `t`, by the check `coord(X, Y) = t`.
  - `[ℚ(t) : ℚ(X)] = n` by the degree check, so `Yⁿ − a(X)` is `Y`'s minimal polynomial over
    `ℚ(X)`. Hence irreducible (G1b, also over `C`), and `ℚ(x)[y]/(yⁿ − a) ≅ ℚ(t)`.
  - In a realization, `E → L` (`x ↦ ev x`, `y ↦ y`) and `ρ` agree on `t`, by the field `coord`.
    Both are ring homs out of the field `ℚ(t)`, so they agree everywhere.
  - `X′(t)·t′ = 1`: the derivative of `ρ(X(t)) = x` by the chain rule for rational functions.
  - G8: `ψ₁ψ₂⁻¹` fixes `t`, so it is the identity.
- **G11, G12** (S2b). Induction on the expression, by G1 (`x`, `y`) and `genVal` (`gen i`).
  `toT` returns `none` on an inverse of zero, so the field inverses agree.
- **G2** (S1).
  - An elementary extension `M` of `F` with `g′ = f` becomes `Scaled M (ι w)`, with
    `(w·D)g = w·f`.
  - The three `IsElementaryOver` disjuncts and `ContainConstants` are invariant under scaling.
  - The converse uses `w⁻¹` and a transport along `Scaled (Scaled F w) w⁻¹ ≅ F`.
- **G4a** (S4). The derivation `w·D` and the tower's `T.D`, pulled through `ρ`, agree on the
  generators:
  - on `t`, by G1;
  - on each `θᵢ`, by the field `steps` and G12, with the chain rule.

  They are derivations of the same field, so they are equal. The repo has this step:
  `Risch.deriv_eq_of_adjoin`, `Lvl.adjoin_gens` and `Tower.D_unique`
  (`Risch/Tower/Uniqueness.lean`; all `#check`ed). Constants are unchanged since `w ≠ 0`.
- **G4** is G12, G1 and G2 on `ρ f`.
- **G3, G3b, G6, G10** are `risch_sound`, `risch_unknown_sound`, `risch_ne_internal` and
  `risch_ne_unknown_of_logTower` on `(T, gOf inp c)` in `toRealization`, transported by G4.
  **G7 and G9** follow from the definition.
- **G5** (S4). Take v1's realization `ρ′` of `T` (`exists_realization`, needs `hreg`):
  - set `L := Scaled L′ (1/ρ′(X′))`, `x := ρ′(X)`, `y := ρ′(Y)`, `ev := ρ′ ∘ (x ↦ X)`;
  - `x′ = 1` (`X′ ≠ 0` since `deg X ≥ 1`), `rad` and `coord` come from the checks, and `steps`
    from G12 and the scaled derivation.

## Corpus impact

From `notes/research/v2-scope-triage.py` (untrusted) on `corpus/explog_excluded.json` (124
entries, 79 with radicals), after the R-log-369 correction.

| | entries now excluded that G0-Q would answer |
|---|---|
| **this ADR** (bottom-level single radical, genus 0, ℚ-point found, exp/log tower above) | **24** |
| with the `x`-free substitution lemma (option, not proposed; decision 4) | **49** (+15 after `θ = e^{qx}`, +10 after `θ = log x`) |
| not reached by either | 30: 18 genuinely mixed; 6 composita; 2 conics without a ℚ-point; 1 genus 3 (its integrand lies in a genus-0 subfield); `2^{√x}`, `10^{√x}` (new constants); `log(sin √x)` (trig) |

**The 24 entries and their expected answers.** These come from `rubi_expected`
(`scripts/make_expcorpus.py`, the corpus's own rule) on Rubi's antiderivatives. Output of
`~/scratch/adr9/v3/expect24.py` (Appendix C):

| expected | entries |
|---|---|
| **`integral`** (22) | R-exp-345, 1081, 1086, 1106, 1107; R-log-221, 222, 223, 224, 226, 227, 434, 454, 455, 456, 468, 483, 533, 574, 575, 577, 578 |
| **`notElementary`, presumed** (2) | **R-log-225** (`log(4x + 4√(x(x−1)) − 1)/x`; Rubi: `CannotIntegrate`); **R-log-524** (`log(1 + √x − x)/x`; Rubi: `PolyLog`) |

- **The independent review ran all 24 end to end** through `rischG0With` with hand certificates:
  every answer equals the expected one (its `Corpus.lean`, 43 s for the 20 not in these tests).
- Draft v1 said that Rubi supplies an antiderivative for all 24. **It does not:** R-log-225 and
  R-log-524 are dilogarithms in `t`. Both run end to end in the tests and answer `notElementary`.
- **Branches.** Each of the 24 satisfies front-end rule 1 as written: one base expression, one
  `n`, integer powers (`x^{3/2}`, `x^{2/3}`, `√(x(x−1))`, `√((x+1)/x)`, …). Its translations
  (`x^{3/2} = x·y`, `log x` as a step `log(X(t))`) are valid for principal branches.

**Effect on answers.**
- These entries move from "excluded" to an answer. None of that is a flip between `integral` and
  `notElementary` (rule 14), but S5 records each.
- **T4 compares each entry with its `rubi_expected` answer** (the table above).
- Four of the 24 already run end to end in the tests, with hand-supplied certificates:
  - R-exp-345: `integral`;
  - R-log-468: `integral`;
  - R-log-524: `notElementary`;
  - R-log-225: `notElementary`.

**Decision 4.**
- The lemma doubles the count (24 → 49). That is substantial by the measure asked for.
- It needs a second front-end transformation and a lemma about log extensions: `ℚ(x, θ, y)` over
  `ℚ(θ, y)`, with `x = (1/q)·log θ`, via `Risch.liouville` and `hasElementaryIntegral_of_liouville`.
  *Guess: 300–900 lines, 1–3 weeks.*
- **Proposal:** a separate small ADR after S5, so this one stays as decided. **The lead decides.**

## What changes for users

- **A new entry point, `rischG0With`.** `risch` itself is unchanged.
- **Input:**
  - the radical (`n`, `a`);
  - the **source**: the integrand and the steps, in `x` and `y`;
  - the coordinate `t`;
  - the stored tower and integrand in `t`;
  - a certificate.

  In the corpus, the untrusted front end (S3) produces all of these from a SymPy expression.
- **Answers:** v1's four answers, with v1's meaning, **about the source integrand in `x` and `y`**
  (G3, G4), or a refusal.
- **Refusals:**
  - **`noCertificate`:** the front end could not parametrize. Its reasons (genus > 0, no ℚ-point
    found, a radical above exp/log, two radicands) are the front end's own and are not certified.
  - **`certificateRejected`:** a certificate bug.
  - **`sourceMismatch`:** the stored problem is not the source written in `t`. That is a
    front-end bug, or a rewritten step argument.
  - **A refusal is not `unknown`:** it claims nothing about the integrand. It is documented like
    `invalidTower`: what it means, why it happens, how to fix the input.
- **The front end's rules** (S3, untrusted, with negative controls):
  1. **One radical, stated syntactically** (review R1). Every radical subterm of the SymPy
     expression must be `Pow(a, k/n)` with:
     - **the same base expression `a`**, by structural equality of the SymPy trees before any
       simplification;
     - **the same `n`**;
     - `k ∈ ℤ`.

     Such a subterm becomes `y^k` (or a fixed `y^j` times a rational function of `x`, from
     `k = qn + j`). Normalizing `a` (its squarefree part, `a = bⁿ·a₀`, `y = b·y₀`) is applied
     **once, to `y` itself, never to a subterm**. Anything else is refused. Under this rule,
     `√(x³)` together with `√x` is refused, since `x³` and `x` are different base expressions;
     so is `√(x(x+1))` with `√((x+1)/x)`.
  2. **Never rewrite a step's argument:** `log x` is stored as `log(X(t))`, and is written so in
     the source as well.
  3. **Numerical cross-check** (review R1). Evaluate at random points:
     - the SymPy integrand;
     - the source `XYExpr`, with `y :=` the principal `a^{1/n}` and each step its principal
       `exp`/`log`.

     Use points on `x > 0`, on `x < 0`, and complex points away from branch cuts; refuse on
     mismatch. The same check compares each step argument with its SymPy original. Its permanent
     negative controls are the documented-limit inputs of Appendix B:
     - the `√(x³)` sign choice;
     - the source-side dropped factor and the source-side `log x = 3 log y` rewrite;
     - the two-radicand merge.
- **What the theorems do not cover:** the translation of the user's SymPy expression into
  `(n, a, src)`, and the choice of `coord`. Everything from `(n, a, coord, src)` on is checked.
  Appendix B's "documented limits" are inputs that pass every check with two different answers,
  because the translation was wrong.

**Residual risks of SymPy → (`n`, `a`, `src`)** (not excluded by any lemma; mitigated by rules 1–3):

| risk | example (Appendix B) | mitigation |
|---|---|---|
| a merge of radical subterms related by an identity valid on part of the domain | `√(x³) ↦ ±x·y` with `y² = x`; `√(x(x+1)) ↦ ±x·y` with `y² = (x+1)/x` | rule 1 refuses (different base expressions); the cross-check sees the sign on `x < 0` |
| a dropped or altered factor in the source | `∫ eˣ/√x` written as `∫ eˣ` | the cross-check (the values differ everywhere) |
| a rewrite of a step argument in the source | `log x` written as `3·log y` | rule 2; the cross-check compares step arguments with their SymPy originals |
| a wrong radicand `a` or index `n` (this fixes what `y` means) | — | the cross-check (`y` is evaluated as the principal `a^{1/n}`) |
| a numerically invisible error (agreement at the sample points only) | — | random points in three regions; not a proof. Accepted as residual risk (lead, 2026-11-08) |
| `coord` changes `unknown`'s cited questions | `t = y` versus `t = 2y` | accepted reading of rule 9c (Decision 1; G3b holds for every `coord`) |
| **SymPy's automatic rewriting at construction** (added 2026-11-09, lead) | `(2x)^(1/3)` ↦ `2^(1/3)·x^(1/3)`; `√x·x^(1/3)` ↦ `x^(5/6)`; `√(x³)` ↦ `x·√x` when `x` is declared positive | the front end parses the input unevaluated (`evaluate=False`): rules 1 and 3 see it as written, and the cross-check's reference is the unevaluated tree. **Not covered:** rewriting done before the text reaches the front end. The corpus's `f_sympy` strings are such text: `make_expcorpus.py` printed them from SymPy objects evaluated while parsing Rubi's Mathematica, so for the corpus "as written" means SymPy's evaluated form |

## Stages, timeboxes, stop triggers

Weeks are focused person-weeks, as in ADRs 0003–0007.

| stage | content | Lean lines | weeks | timebox (calendar) | uncertainty |
|---|---|---|---|---|---|
| **S0** | this draft; checklist; independent review (done); **sign-off** | ~690 (done: draft + tests) | 1 | — | low |
| **S1** | D7 (done in the draft: the structure and its instances) and G2 | 200–600 | 1–2 | **2 days** | medium (`ElementaryTower` transport) |
| **S2** | `subst`/`degX`/`evalCoord` specifications against Mathlib (`Frac.toRFEquiv`, `RatFunc.liftRingHom`, `Polynomial.algEquivOfTranscendental`), G1, G1b, G8 | 600–1,800 | 2–4 | **4 days**; of which the transfer: **2 days or 800 lines** (T2) | **medium–high** (the substitution transfer) |
| **S2b** | the source: `toT`/`checkSrc` specifications, G11, G12; D4's `steps` field in use | 400–1,200 | 1–3 | **3 days** | medium (the induction through `Option` and `Lvl.gens`) |
| **S3** | the front end (Python, untrusted): parametrize (`n = 2`, squarefree part of degree ≤ 2, a ℚ-point at `∞` or by search; `n ≥ 3` with two rational branch points), choose `coord`, translate to `XYExpr` (rule 1, syntactic), write the stored problem literally (rule 2), emit the certificate; **the numerical cross-check (rule 3)**; negative controls: corrupted certificates, a rewritten step, and Appendix B's four documented-limit inputs must be refused | 0 (Python 400–1,000, of which the cross-check 100–200) | 1–2 | 3 days | low–medium |
| **S4** | G4a (via `Risch.deriv_eq_of_adjoin`, `Lvl.adjoin_gens`, `Tower.D_unique`), G4, G3, G3b, G5, G6, G7, G9, G10; the tests become a test file, keeping the four guards marked "KEEP in Test/" (sole catchers of draft mutants, Appendix C) | 500–1,500 | 2–4 | 4 days | low–medium (G4a's core step exists) |
| **S5** | corpus: runner, the 24 entries against their `rubi_expected` answers, records, rule-14 notes | 100–400 (+ Python 200–500) | 1 | 2 days | low |

- **Total Lean: 1,800–5,500 lines (S1–S5), 8–16 focused weeks.** The stage rows sum to 1,800–5,500
  and 8–16, with S0 not counted in the weeks.
  - Draft v1 said 1,400–4,300 and 7–14; its rows summed to 7–13. The difference is S2b, F1's fix:
    400–1,200 lines and 1–3 weeks.
  - `v2-scope.md` §6 estimated 2,000–6,800 lines with a tower representation in `y`, which
    decision (2) removed.
  - **Calendar guess: 2–3 weeks.** The timeboxes are caps and sum to 18 working days.
- **Calibration:**
  - P10 was estimated at about 1,200 lines and grew to 7,200–12,250 (ADR 0006, line 557).
  - ADR 0007's stage proofs came in **under** estimate: 210 lines against 600–1,000 (ADR 0007,
    line 693).
  - So the range is wide on purpose. The main unknowns are S2's transfer between the computable
    `Frac` and Mathlib's `RatFunc`, and S2b's induction.
  - **Assets for S2,** all `#check`ed:
    - `Frac.toRFEquiv : Frac K ≃+* RatFunc K` and `Frac.toRFHom`;
    - `RatFunc.finrank_eq_max_natDegree`, `RatFunc.liftRingHom`, `RatFunc.liftAlgHom`,
      `Polynomial.algEquivOfTranscendental` (v2 gave the bare name, which does not resolve;
      review R6);
    - `RatFunc.Luroth.algEquiv`, which needs `import Mathlib.FieldTheory.RatFunc.Luroth` (`Risch`
      does not import it).
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (S1).** Stop and report options at 2 days or 600 lines. Also stop if the `Scaled`
    instance forces any change under `Risch/DifferentialAlgebra/` (a sign-off area).
  - **T2 (S2).** Stop and report if the `subst` ↔ `RatFunc` transfer alone reaches 2 days or 800
    lines, or S2 as a whole reaches 4 days. Fallback: replace `subst` by an explicit
    polynomial-composition certificate.
  - **T2b (S2b).** Stop at 3 days or 1,200 lines.
  - **T3.** If any statement turns out false (G8 and G12 are the least checked), stop. Do not
    patch the text; bring the counterexample.
  - **T4 (rule 14).** S5 compares each entry's answer with its `rubi_expected` answer (22
    `integral`, 2 `notElementary` presumed; "Corpus impact"). On any difference, and on `unknown`
    or a refusal, stop and report before committing.
  - **T5 (scope).** Stop if anything needs an algebraic step in `Tower`, places, divisors,
    number-field constants, a radical above exp/log, or a checked rewrite of a step's argument.
  - **T6 (parallel work).** Stop and re-check G3, G3b, G5, G6, G7, G10 and D6 if the conjecture
    K-plan or any other work changes:
    - the text of `risch_sound`, `risch_ne_internal`, `risch_unknown_sound`,
      `risch_ne_unknown_of_logTower` or `exists_realization`;
    - or any definition they or this draft's statements and checkers use: `risch`'s signature,
      `RischResult`, `UnknownReason`, `PLDQ`, `PLDQ.Holds`, `IsExpLogDerivElt`,
      `RischResult.Holds`, `Realization`, `IsRegularTower`, `Tower`, `Tower.D`,
      `Tower.IsLogTower`, `Tower.stepAt`, `Tower.prefix`, `Lvl`, `Lvl.up`, `Lvl.x`, `Lvl.t`,
      `Lvl.gens`, **`Frac` and its reduced-fraction invariant** (which `degX` and the semantic
      `=` in `checkParam` rest on: with non-reduced representatives the `y² = x²` forgery would
      pass; review R7), `HasElementaryIntegral`, `HasElementaryIntegralAnyConstants`, `emb`;
    - or the lemmas S4 plans to use: `Risch.deriv_eq_of_adjoin`, `Lvl.adjoin_gens`,
      `Tower.D_unique`.

    Changes to `risch`'s behaviour or speed (P14) do not affect the proofs. They can change the
    path tests and S5: re-run them.

## Pre-sign-off checklist (CLAUDE.md), run on draft v3

### 1. Rule 9c table

| stage / checker | input | witness or problem data | source |
|---|---|---|---|
| `checkParam` | `inp.n`, `inp.a`, `inp.coord` | problem data | the input |
| | `c.X`, `c.Y` | **witness** | producer (untrusted) |
| `checkSrc` | `inp.src`, `inp.T`, `inp.f` | problem data | the input |
| | `c.X`, `c.Y` (through `toT`) | witness, **unique** among passing ones (G8) | — |
| `gOf` | `inp.f` | problem data | the input |
| | `c.X` | witness, unique (G8) | — |
| `risch` call | `inp.T` | problem data, **checked against the source** | the input |
| | `gOf inp c` | **computed** from `f` and the witness | — |
| `unknown`'s cited questions | `PLDQ inp.T` list | **computed** by `risch` from `(T, gOf inp c)` | not supplied; G3b states them as the run's |
| `rischG0Core` | `solve`, `prod` | the solver (statements: `risch`) and an untrusted producer | statements hold for every `prod`; G7 for every `solve` |

- **No problem data is supplied by a witness.**
- `coord`, `src`, `T` and `f` are problem data written by an untrusted front end. `checkSrc` ties
  `T` and `f` to `src`, and the statements speak about `src`.
- **`coord` is a front-end choice that the cited questions depend on.** This is accepted as a
  reading of rule 9c (lead, 2026-11-08; review R2): sub-problems are computed by the run from the
  input, `coord` included, and G3b holds for every `coord`.
- The remaining untrusted step is SymPy → `src`. It is stated under "What changes for users", with
  its front-end rules.

### 2. Degenerate settings (machine-checked where feasible; Appendix B)

| setting | result | backed by |
|---|---|---|
| `n = 0` (`a = 1`, constant `X`, `Y = t`) | **passes every check except `1 ≤ n`.** Without that clause, G5 would be false | `#guard`s: rejected; its three other checks pass |
| `n = 1`; `a = 0`, `n = 1` (`y = 0`) | honest, accepted | `#guard`s |
| `a = 0`, `n = 2` | rejected | `#guard` |
| `a` a perfect power (`y² = x²`) | **passes every check except the degree check** | `#guard`s |
| `a` constant (`y³ = 2`) | rejected | `#guard` (one candidate); G1b's proof covers all |
| zero witnesses | rejected | `#guard`s |
| `X` constant (a pole substituted) | rejected by the degree check; `subst 1 (1/(x−1)) = 0` shows the hazard | `#guard` |
| empty, wrong, non-generating, `y`-power ≥ `n` coordinates | rejected; a trailing zero is accepted (honest) | `#guard`s |
| a reparametrized certificate (`t ↦ 1/t`) | rejected (G8's content) | `#guard` |
| **source:** zero steps vs one stored; two vs one; wrong kind; a step argument `θ₀ = exp(θ₀)` (rejected by its value); a generator beyond the tower; an inverse of zero | each `checkSrc = false` | `#guard`s |
| **source:** a step argument naming its own generator and cancelling it (`exp(y + θ₀ − θ₀)`) | accepted, with the stored value and the same meaning (only values are checked; v2's `genBound` clause, which rejected it, was redundant: review R3) | `#guard` |
| **source-side bugs** (the dropped factor or the `log x = 3 log y` rewrite made in the source; the `√(x³)` sign choice) | **pass every check**: outside the checked part. Documented limits; front-end rules 1–3 | `#guard`s (they pass, with the answers shown) |
| **source:** a dropped factor (stored `f` ≠ source) | `sourceMismatch` (v1: `integral`) | `#guard` |
| **source:** a rewritten step argument (`log x` stored as `log t`, `f = 3tθ`: draft v1's P468) | `sourceMismatch` | `#guard` |
| **source:** a merged log constant (`log x − 3 log y` stored as `0` with one step, or with step 0 rewritten) | `sourceMismatch`; the literal steps pass and give `invalidTower` | `#guard`s |
| zero integrand | `integral` | `#guard` (path) |
| non-reduced `X` | impossible: `Lvl 0 = Frac ℚ` holds reduced fractions only | by type (`Frac`'s invariant) |
| characteristic `p` | not applicable: `Lvl 0` is over ℚ; G1b assumes `CharZero` | — |
| zero derivation | impossible: `x_deriv : x′ = 1`. For `Scaled`, `w = 0` gives the zero derivation, which G2's `w ≠ 0` excludes | `#guard` (D7, `w = 0`) |
| any `T`, any `f` (outside the call-site shape) | allowed: `risch` is sound on every tower; an irregular one gives `invalidTower` | `#guard` (path, `ℚ(t)(log 1)`) |

### 3. Honest-input controls (every reject or "no" exit)

- **`checkParam` false:** 8 honest certificates are accepted.
- **`checkSrc` false:** every path input passes, including R-log-524 and R-log-225 (their answers
  are reached only through both checks), and the literal log tower.
- **`refused noCertificate`:** a producer returning a certificate yields `answer`. A producer
  returning none yields this refusal.
- **`refused certificateRejected`**, **`sourceMismatch`:** only on failing inputs. The honest
  inputs above pass.
- **`notElementary`:** v1's exit, with v1's controls. The integrable path tests do not reach it.

### 4. No unstated signatures

Every stage has a stated lemma:
- the certificate checker: G1, G1b, G8;
- the source checker: G11, G12;
- the scaling: G2;
- the realization transfer: G4a, G4;
- the run: G3, G3b, G6, G7, G9, G10;
- non-vacuity: G5.

The producer and the SymPy → `src` translation are untrusted and have no lemma by design. G9
states all that is claimed about the producer.

### 5. Path coverage

`rischG0With` has seven exits. Each lands in a stated statement:

| exit | statement | end-to-end test (Appendix B) |
|---|---|---|
| `refused noCertificate` | G9 | `#guard` (producer `none`) |
| `refused certificateRejected` | G9 | `#guard` (degree-4 forgery) |
| `refused sourceMismatch` | G9 | `#guard`s (dropped factor; v1's rewritten R-log-468; merged log constant) |
| `answer … integral` | G3 via G4 | R-exp-345 (exp tower); R-log-468 stored literally (log tower, `n = 3`); `∫ √(x²+1)` (no tower, `t = x + y`); zero integrand |
| `answer … notElementary` | G3 via G4 | `∫ eˣ/√x` (the Gaussian in `t`); R-log-524; R-log-225 (`t = x + y`) |
| `answer … invalidTower` | G3 | `ℚ(t)(log 1)`; the literal log-constant tower `ℚ(t)(log t³)(log t)` |
| `answer … unknown` | G3b, G7 | **no end-to-end input exists**: since ADR 0007's switch, no recorded input makes `risch` answer `unknown` (`corpus/explog_results.json`: 0; `Test/B1PathTestV.lean` uses the pre-switch `rischV`). **Pass-through is tested with a constructed solver** (`fakeSolve`): one cited question about the stored tower's exp step (`j = 0`) comes through as `unknown 1`, another reason as `unknown other`, and refusals come before the solver |

- **The README fate table was not checked:** G0-Q adds an entry point and changes no README claim
  about `risch`. The README gains a section at S5.

### 6. Stand-ins

- **The path tests hand-supply the certificate and the source,** standing in for S3's front end.
  S5 re-runs them with the front end's output.
- **The `unknown` test's solver is constructed:** it is a stand-in for an input that does not
  exist.
- (v2's `native_decide` side proofs in P524 and P225 are now `decide +kernel`, review R5; no
  stand-in remains there.)

All are temporary and recorded here.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a certificate is accepted whose `X, Y` do not invert `coord` in a realization | the transformed problem is about a different function | `checkParam_sound` |
| the radical is reducible (`y² = x²`), so `ℚ(x, y) ≠ ℚ(t)` | the answer is about a smaller field | `checkParam_irreducible`, `checkParam_sound` |
| `n = 0` or constant `X`: the scale factor is `0`, or `x` is constant | vacuous or false answers | `checkParam_sound`, `exists_origRealization` |
| **the stored integrand or tower is not the source** (the front end's two outputs disagree, e.g. a dropped factor in the stored form) | an answer about another integrand | `checkSrc_sound`, `toT_sound`, `rischG0_sound` |
| **the stored form rewrites a step argument** (fixing a log constant or an exp factor) | an answer that depends on a constant no step fixes | `checkSrc_sound`, `rischG0_refused_iff` |
| a source expression's value is misread (inverse of zero, a generator out of range or used before its step) | the meaning lemma fails silently | `toT_sound`, `checkSrc_sound` |
| the transferred realization changes constants or the derivation | v1's answer applies to the wrong field | `toRealization_ρ`, `rischG0_answer_iff` |
| the answer about `f·X′` is transferred wrongly to the source integrand | wrong `integral` or `notElementary` | `rischG0_answer_iff`, `hasElementaryIntegral_scale_iff`, `rischG0_sound` |
| a statement uses `L`'s derivation where the scaled one is meant | a true-looking statement about the wrong derivation | `hasElementaryIntegral_scale_iff`, `toRealization_ρ` (both typed in `Scaled`, a structure; misuse is a type error, pinned in the tests) |
| the sub-problem depends on the chosen witness (rule 9c) | `unknown` cites chosen questions | `checkParam_unique`, `rischG0_unknown_sound` |
| the solver's answer is altered on the way out | an answer the solver did not give | `rischG0Core_answer` |
| a refusal read as a claim, or confused with `unknown` | an overclaim | `rischG0_refused_iff` |
| no realization exists | every statement holds vacuously | `exists_origRealization` |
| internal errors pass through | `internalError` answers | `rischG0_ne_internal` |
| log towers answer `unknown` | lost completeness | `rischG0_ne_internal`, `rischG0_correct_logTower` |

**Not excluded by a lemma** (residual risk; the list under "What changes for users"):
- SymPy → (`n`, `a`, `src`): a wrong merge of radical subterms, a source-side dropped factor or
  step rewrite, a wrong radicand. Mitigated by front-end rules 1–3 (syntactic rule; no rewriting;
  numerical cross-check), with Appendix B's documented limits as negative controls.
- the choice of `coord`, which the cited questions depend on: accepted reading of rule 9c.

`check_failure_sites.py` output: Appendix C.

## Changes from draft v2 (the independent review's findings)

| finding | resolution |
|---|---|
| **R1** (medium–high) SymPy → source wider than stated; rule 1 ambiguous; Decision 1 overclaimed | **Fixed (text and S3; no statement change).** Rule 1 stated syntactically (same base expression structurally, same `n`, integer powers; normalization once, to `y`). Rule 3, the numerical cross-check, added to S3 (`x > 0`, `x < 0`, complex points off branch cuts; refuse on mismatch). The review's examples (`√(x³)` sign choice, source-side dropped factor, source-side log rewrite) are now tests ("documented limits") and S3's negative controls. Decision 1 and the two failure-site rows narrowed to "the stored problem is the source". A residual-risk list for SymPy → (`n`, `a`, `src`), and a "not excluded by a lemma" list under the failure-site table |
| **R2** (medium–low) `coord` and cited questions | **Recorded** as an accepted reading of rule 9c (Decision 1, checklist item 1, residual list); G3b holds for every `coord` |
| **R3** (low) redundant `genBound` clause | **Dropped** (`checkSrc` and `XYExpr.genBound`; a definition change, no statement change). The cancelling input is an honest test; the self-referential step stays rejected by its value |
| **R4** (low) no checker mutants | **Added.** 17 draft mutants (the review's 14 non-surviving kinds, its `w·w·D` variant, and four new ones: `coordShift`, `kindSwap`, `yIsX`, `genOff`), all killed (Appendix C). The four guards that alone kill a mutant (`noRad`, `noN`, `noKind`, `invNoZero`) are marked "KEEP in Test/" |
| **R5** (low) `native_decide` | **Replaced** by `decide +kernel` |
| **R6** (low) a wrong name | **Fixed:** `Polynomial.algEquivOfTranscendental` (`#check`ed) |
| **R7** (low) T6 incomplete | **Extended:** `Frac` and its invariant, `Lvl.up`, `Lvl.x`, `Lvl.t`, `Tower.stepAt`, `Tower.prefix`, `IsExpLogDerivElt`, and the S4 lemmas |
| **R8** (low) the D7 `Algebra` instance; S4 assets | **Fixed.** `Scaled.instAlgebra` with explicit hypotheses `[Field C] [Field L] [Algebra C L]`; `#synth` shows no `CharZero (Scaled …)`, so no `Algebra ℚ` diamond. S4 cites `Risch.deriv_eq_of_adjoin`, `Lvl.adjoin_gens`, `Tower.D_unique` |

## Changes from draft v1 (the self-review's findings)

| finding | resolution |
|---|---|
| **F1** (high) the guarantee stopped at the stored problem; front-end choices flipped answers | **Fixed as instructed.** Source expressions in `x`, `y` (D1a); `checkSrc` (D3a) with no rewriting of step arguments; realizations stated in `x`, `y` (D4's `steps`; the `t`-based `deriv` field removed); answers about the source integrand (D6); a third refusal, `sourceMismatch`; new statements G11, G12; G9 extended. The review's demonstrations are tests: the dropped factor and v1's R-log-468 are refused, and the merged log constant is refused while the literal steps give `invalidTower`. R-log-468 is now stored literally (`log(t³)`); still `integral`, not a flip. The front-end rule "merge only powers of one radicand" is stated; its limit is a test. Estimate: S2b, +400–1,200 lines, +1–3 weeks |
| **F2** (high) two entries are not integrable; T4 wrong | **Fixed.** Per-entry expectations from `rubi_expected` (22 `integral`, 2 `notElementary`); T4 compares against them. R-log-224 and R-log-225 are separated in the text; R-log-524 and R-log-225 are path tests (`notElementary`) |
| **F3** (medium) the type synonym did not enforce the derivation; no sanity tests | **Fixed.** `Scaled` is a one-field structure with proved `Field`/`Differential` instances; `toScaled` is gone (`Scaled.of`). Six sanity `#guard`s and a `#guard_msgs` pinning the misuse as a type error, with a negative control (Mut6) |
| **F4** (medium) no input for the `unknown` test | **Fixed as instructed.** The run takes the solver as a parameter (`rischG0Core`); a constructed solver tests the pass-through; G7 states it. The ADR says that no end-to-end input exists |
| **F5** (low–medium) T6 scope; the independence claim | **Fixed.** T6 lists the definitions; the claim is limited to proofs (Context) |
| **F6** (low) estimate arithmetic; T2 | **Fixed.** Totals recomputed from the rows; T2: 2 days or 800 lines for the transfer, inside S2's 4 days; the calendar guess is set against the timebox sum |
| **F7** (low) stale counts in `v2-scope.md` | **Fixed** on this branch: lines 35, 40, 363, 367, 376–377, 380–383, 393, 617, 689 |
| **F8** (low) the mutation control came from an older test file | **Fixed.** Six mutants, each made from the final `DraftTests.lean` by an asserted single replacement (Appendix C) |
| **F9** (low) no failure-site rows for F1 | **Fixed.** Rows for the stored problem, step rewrites, expression values, the derivation mix-up and the pass-through |

## Lead's answers (2026-11-08) to v2's questions

1. **Decision 2's reading:** the transformed problem is **stored and checked** against the source
   (as in v2).
2. **The expression type:** our own `XYExpr` now. **Follow-up:** align it with ADR 0008's `Expr`
   once both ADRs are signed off.
3. **The untrusted SymPy → source step:** acceptable with rule 1 (syntactic) and the numerical
   cross-check, recorded as residual risk.
4. **`sourceMismatch`** as a third refusal reason: yes.
5. **D7:** yes, with R8 (explicit `Algebra` hypotheses).
6. **The substitution lemma:** its own ADR, after S5.

---

## Appendix A: the Lean draft (`~/scratch/adr9/v3/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0009 draft v3: G0-Q, genus-0 radicals by a checked rational parametrization

**Scratch draft for sign-off. Statements only: every headline proof is `sorry` (D7's instance is
proved). Never on `main`.**

The problem (D1, `G0Input`): `∫ f dx` where `y` is a radical, `yⁿ = a(x)` with `a ∈ ℚ(x)`.
- **The source** (D1a, `Source`): the user's integrand and the argument of each exp/log step, as
  expressions in `x`, `y` and the earlier steps' generators (`XYExpr`). This is what the
  statements speak about.
- **The stored transformed problem:** a coordinate `t = Σ cᵢ(x)·yⁱ` (`coord`), and a v1 tower `T`
  with integrand `f`, written in `t` (v1's `Lvl.x 0` read as `t`).

The witness (D2, `ParamCert`): the inverse map `x = X(t)`, `y = Y(t)`. Two checkers:
- `checkParam` (D3): `1 ≤ n`, `Yⁿ = a(X)`, `coord(X, Y) = t`, `deg X = n`;
- `checkSrc` (D3a): the stored tower and integrand are exactly the source under `x = X(t)`,
  `y = Y(t)`, **step by step, with no rewriting** of a step's argument.

The run (D5, `rischG0With`) calls v1's `risch` on `T` and `g = f · X′(t)`.

Meaning (D4, D6): `OrigRealization` is a differential field `L` with constants `C`, containing `x`
with `x′ = 1`, `y` with `yⁿ = a(x)`, and the generators, each satisfying the exp or log equation
**of its source argument, evaluated in `x` and `y`**. Answers speak about the source integrand
evaluated there. `Scaled L w` (D7) is `L` with the derivation `w · D`, as a one-field structure.
-/

universe u

namespace Risch.G0

open Risch Risch.Run
open scoped Differential

/-! ## Computable helpers -/

/-- `ℚ(x) → ℚ(t)`, `x ↦ z`: evaluate a reduced fraction at `z` (numerator over denominator,
each by `eval₂`). Division by zero gives `0`; `checkParam` only substitutes into `X` of positive
degree, where no denominator vanishes (G1). -/
def subst (z : Lvl 0) (g : Lvl 0) : Lvl 0 :=
  (show Frac ℚ from g).1.num.eval₂ (Rat.castHom (Lvl 0)) z /
    (show Frac ℚ from g).1.den.eval₂ (Rat.castHom (Lvl 0)) z

/-- The degree of a reduced fraction: `max(deg num, deg den)` (= `[ℚ(t) : ℚ(X)]`, by
`RatFunc.finrank_eq_max_natDegree`). Reduced representatives are canonical (`Frac`), so this
is a function of the element. -/
def degX (X : Lvl 0) : ℕ :=
  max (show Frac ℚ from X).1.num.natDegree (show Frac ℚ from X).1.den.natDegree

/-- `Σ cᵢ(X)·Yⁱ`: the coordinate polynomial evaluated at `x = X`, `y = Y`. -/
def evalCoord (coord : List (Lvl 0)) (X Y : Lvl 0) : Lvl 0 :=
  (coord.zipIdx.map fun p => subst X p.1 * Y ^ p.2).sum

/-- Level 0 inside level `m`. -/
def from0 : (m : ℕ) → Lvl 0 →+* Lvl m
  | 0 => RingHom.id _
  | m + 1 => Lvl.up.comp (from0 m)

/-- The `i`-th step's generator (0-based), at level `m`; `none` if `i ≥ m`. -/
def genAt (m i : ℕ) : Option (Lvl m) :=
  if h : i + 1 < m + 1 then some (Lvl.gens m ⟨i + 1, h⟩) else none

/-! ## D1a: source expressions (the user's problem, in `x` and `y`) -/

/-- **D1a.** An expression in `x`, the radical `y` and the generators of earlier steps
(`gen i`, 0-based), with rational constants. Exp and log are not nodes: each is a tower step
(`SrcStep`), referred to by `gen`. -/
inductive XYExpr where
  | x
  | y
  | gen (i : ℕ)
  | rat (q : ℚ)
  | add (a b : XYExpr)
  | neg (a : XYExpr)
  | mul (a b : XYExpr)
  | inv (a : XYExpr)
  | pow (a : XYExpr) (k : ℕ)
  deriving Repr, Inhabited

/-- The kind of a tower step. -/
inductive StepKind where
  | log
  | exp
  deriving DecidableEq, Repr

/-- **D1a.** A source step: `θ = log(arg)` or `θ = exp(arg)`. -/
structure SrcStep where
  kind : StepKind
  arg : XYExpr

/-- **D1a.** The user's problem: the steps, in order, and the integrand. -/
structure Source where
  steps : List SrcStep
  f : XYExpr

/-- **The value of a source expression** in a field, given `x`, `y` and the generators. The
inverse is the field inverse; `checkSrc` excludes inverting zero. -/
def XYExpr.eval {L : Type u} [Field L] (x y : L) (θ : ℕ → L) : XYExpr → L
  | .x => x
  | .y => y
  | .gen i => θ i
  | .rat q => (q : L)
  | .add a b => a.eval x y θ + b.eval x y θ
  | .neg a => -a.eval x y θ
  | .mul a b => a.eval x y θ * b.eval x y θ
  | .inv a => (a.eval x y θ)⁻¹
  | .pow a k => a.eval x y θ ^ k

/-! ## D1–D3: the input, the witness, the checkers -/

/-- **D1.** The problem: the radical `yⁿ = a`, the source (in `x`, `y`), the coordinate
`t = Σ coord[i]·yⁱ`, and the stored v1 tower `T` with integrand `f`, written in `t` (`Lvl.x 0`
read as `t`). All of it is problem data, written by an untrusted front end; `checkSrc` ties the
stored part to the source. Nothing here is a witness. -/
structure G0Input where
  n : ℕ
  a : Lvl 0
  coord : List (Lvl 0)
  src : Source
  m : ℕ
  T : Tower m
  f : Lvl m

/-- **D2.** The witness: the inverse parametrization `x = X(t)`, `y = Y(t)`. -/
structure ParamCert where
  X : Lvl 0
  Y : Lvl 0

/-- **D3.** The certificate checker. Equalities in `Lvl 0` are of reduced fractions, hence
semantic. -/
def checkParam (inp : G0Input) (c : ParamCert) : Bool :=
  decide (1 ≤ inp.n) &&
  decide (c.Y ^ inp.n = subst c.X inp.a) &&
  decide (evalCoord inp.coord c.X c.Y = Lvl.x 0) &&
  decide (degX c.X = inp.n)

/-- **D3a.** A source expression written in `t`, at level `m`: `x ↦ X(t)`, `y ↦ Y(t)`,
`gen i ↦ tᵢ`. `none` if a generator index is out of range or an inverse's argument is `0`. -/
def toT (c : ParamCert) (m : ℕ) : XYExpr → Option (Lvl m)
  | .x => some (from0 m c.X)
  | .y => some (from0 m c.Y)
  | .gen i => genAt m i
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← toT c m a) + (← toT c m b))
  | .neg a => do pure (-(← toT c m a))
  | .mul a b => do pure ((← toT c m a) * (← toT c m b))
  | .inv a => do
      let v ← toT c m a
      if v = 0 then none else pure v⁻¹
  | .pow a k => do pure ((← toT c m a) ^ k)

/-- The stored tower's steps, each with its argument lifted to the top level. -/
def argsTop : {m : ℕ} → Tower m → List (StepKind × Lvl m)
  | 0, .base => []
  | _, .snoc T (.log u _) => ((argsTop T).map fun p => (p.1, Lvl.up p.2)) ++ [(.log, Lvl.up u)]
  | _, .snoc T (.exp b) => ((argsTop T).map fun p => (p.1, Lvl.up p.2)) ++ [(.exp, Lvl.up b)]

/-- **D3a. The source check:** the stored tower and integrand are the source written in `t`.
- the same number of steps;
- step `i`: the same kind; its source argument, written in `t`, **equals the stored argument**
  (no rewriting: `log x` must be stored as `log(X(t))`). Which generators the source expression
  names is not checked: only its value is used (an argument naming its own generator and
  cancelling it has the stored value; review R3);
- the integrand, written in `t`, equals the stored `f`.
Comparisons are at the top level; `Lvl.up` is injective, so this is equality at the step's own
level. -/
def checkSrc (inp : G0Input) (c : ParamCert) : Bool :=
  decide (inp.src.steps.length = inp.m) &&
  ((inp.src.steps.zip (argsTop inp.T)).zipIdx.all fun q =>
    decide (q.1.1.kind = q.1.2.1) && decide (toT c inp.m q.1.1.arg = some q.1.2.2)) &&
  decide (toT c inp.m inp.src.f = some inp.f)

/-- The transformed integrand `g = f · X′(t)`, computed from the problem and the witness. -/
def gOf (inp : G0Input) (c : ParamCert) : Lvl inp.m :=
  inp.f * from0 inp.m (Tower.base.D c.X)

/-! ## D5: the answer and the run -/

/-- Why `rischG0` refused. **Not `unknown`:** a refusal makes no mathematical claim about the
integrand. -/
inductive RefuseReason where
  /-- The producer returned no certificate (genus > 0, no ℚ-point found, or a radicand it
  does not handle). -/
  | noCertificate
  /-- The producer's certificate failed `checkParam` (a producer bug). -/
  | certificateRejected
  /-- The stored tower or integrand is not the source written in `t` (a front-end bug, or a
  rewrite of a step's argument). -/
  | sourceMismatch
  deriving DecidableEq, Repr

/-- **D5.** The answer: the solver's answer on the transformed problem, with the certificate and
both checks, or a refusal. -/
inductive G0Result (inp : G0Input) where
  | answer (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
      (r : RischResult inp.T (gOf inp c))
  | refused (why : RefuseReason)

/-- **D5.** The run with a given solver (tests pass a constructed one; `rischG0With` passes
`risch`), for any (untrusted) producer of certificates. -/
def rischG0Core (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : G0Input → Option ParamCert) (inp : G0Input) : G0Result inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkParam inp c = true then
      if hs : checkSrc inp c = true then .answer c hc hs (solve inp.T (gOf inp c))
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **D5.** The run: `rischG0Core` with v1's `risch`. -/
def rischG0With (prod : G0Input → Option ParamCert) (inp : G0Input) : G0Result inp :=
  rischG0Core (fun T g => risch T g) prod inp

/-! ## D7: the scaled derivation -/

/-- **D7. The scaled derivation** (needs sign-off: a `Differential` instance). `Scaled L w` is
`L` with the derivation `w · D`. **A one-field structure**, not a type synonym: a `Scaled` value is
never an `L`, so no statement can silently use `L`'s derivation on it (review F3; the misuse is a
type error, pinned in the tests). Instances and the derivation's laws are proved. -/
structure Scaled (L : Type u) (w : L) where
  of ::
  val : L

namespace Scaled
variable {L : Type u} (w : L)
def equiv : Scaled L w ≃ L := ⟨val, of, fun _ => rfl, fun _ => rfl⟩
instance [Field L] : Field (Scaled L w) := (equiv w).field
def ringEquiv [Field L] : Scaled L w ≃+* L := (equiv w).ringEquiv
@[simp] lemma ringEquiv_apply [Field L] (a : Scaled L w) : ringEquiv w a = a.val := rfl
@[simp] lemma ringEquiv_symm_apply [Field L] (a : L) : (ringEquiv w).symm a = of a := rfl
lemma val_injective : Function.Injective (val : Scaled L w → L) := (equiv w).injective
@[simp] lemma val_add [Field L] (a b : Scaled L w) : (a + b).val = a.val + b.val := rfl
@[simp] lemma val_mul [Field L] (a b : Scaled L w) : (a * b).val = a.val * b.val := rfl
@[simp] lemma val_one [Field L] : (1 : Scaled L w).val = 1 := rfl
@[simp] lemma val_zero [Field L] : (0 : Scaled L w).val = 0 := rfl
@[simp] lemma val_zsmul [Field L] (r : ℤ) (a : Scaled L w) : (r • a).val = r • a.val :=
  map_zsmul (ringEquiv w) r a
@[simp] lemma val_smul_scaled [Field L] (a b : Scaled L w) : (a • b).val = a.val * b.val := rfl

/-- **D7.** The scaled derivation `w · D`, on the wrapper. -/
instance [Field L] [Differential L] : Differential (Scaled L w) where
  deriv :=
  { toFun := fun a => of (w * a.val′)
    map_add' := fun a b => val_injective w (by simp [mul_add])
    map_smul' := fun r a => val_injective w (by
      change w * (r • a).val′ = (r • of (w * a.val′) : Scaled L w).val
      rw [val_zsmul, val_zsmul, Derivation.map_smul, mul_smul_comm])
    map_one_eq_zero' := val_injective w (by simp)
    leibniz' := fun a b => val_injective w (by simp; ring) }

@[simp] lemma val_deriv [Field L] [Differential L] (a : Scaled L w) : (a′).val = w * a.val′ := rfl
/-- **D7.** The algebra structure of `Scaled L w` over any `C` that `L` is an algebra over
(through `ringEquiv`; review R8: hypotheses explicit, nothing else assumed). There is no
`CharZero (Scaled L w)` instance, so Mathlib's `Algebra ℚ` on division rings of characteristic 0
does not also apply: no diamond at `C = ℚ`. -/
noncomputable instance instAlgebra {C : Type u} [Field C] [Field L] [Algebra C L] :
    Algebra C (Scaled L w) :=
  ((ringEquiv w).symm.toRingHom.comp (algebraMap C L)).toAlgebra

end Scaled

/-! ## D4, D6: meaning -/

/-- The generators' images: `θ i = ρ(tᵢ)` for `i < m`, else `0`. -/
def genVal {m : ℕ} {L : Type u} [Field L] (ρ : Lvl m →+* L) (i : ℕ) : L :=
  if h : i + 1 < m + 1 then ρ (Lvl.gens m ⟨i + 1, h⟩) else 0

/-- **D4.** A realization of the problem in `L`, over the constants `C`, **stated in `x` and
`y`**: `x′ = 1`, `yⁿ = a(x)`, and each generator satisfies the exp or log equation of its
**source** argument, evaluated in `x`, `y` and the earlier generators. `ρ` embeds the problem's
field (its stored levels, written in `t`) with `t ↦ coord(x, y)`; no derivative is stated in
terms of `t`. -/
structure OrigRealization (inp : G0Input) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  /-- The problem's field inside `L` (its stored levels, written in `t`). -/
  ρ : Lvl inp.m →+* L
  /-- Rational functions of `x`. -/
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ inp.n = ev inp.a
  coord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  /-- Step `i` of the source: `θᵢ′ = u′/u` (log) or `θᵢ′ = u′·θᵢ` (exp), `u` its source argument
  evaluated in `x`, `y` and the generators. -/
  steps : ∀ (i : ℕ) (s : SrcStep), inp.src.steps[i]? = some s →
    match s.kind with
    | .log => (genVal ρ i)′ =
        Differential.logDeriv (s.arg.eval (ev (Lvl.x 0)) y (genVal ρ))
    | .exp => (genVal ρ i)′ = (s.arg.eval (ev (Lvl.x 0)) y (genVal ρ))′ * genVal ρ i
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- A source expression's value in a realization: `x`, `y` and the generators. -/
def OrigRealization.srcVal {inp : G0Input} (R : OrigRealization inp C L) (e : XYExpr) : L :=
  e.eval (R.ev (Lvl.x 0)) R.y (genVal R.ρ)

/-- The scale factor `w = X′(t)` of a realization. -/
def OrigRealization.w {inp : G0Input} (R : OrigRealization inp C L) (c : ParamCert) : L :=
  R.ρ (from0 inp.m (Tower.base.D c.X))

/-- **D6.** What an answer means: about the **source** integrand, evaluated in `x` and `y`.
`unknown` and refusals claim nothing (their content is G3b and G9). -/
def G0Result.Holds {inp : G0Input} (R : OrigRealization inp C L) : G0Result inp → Prop
  | .answer _ _ _ (.integral _ _) => HasElementaryIntegral L (R.srcVal inp.src.f)
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True

/-! ## Statements for sign-off -/

/-- **G1** (the certificate's meaning). A checked certificate makes `x = X(t)`, `y = Y(t)`,
`t′ · X′(t) = 1` in every realization. -/
theorem checkParam_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (R : OrigRealization inp C L) :
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.w c * (R.ρ (from0 inp.m (Lvl.x 0)))′ = 1 := sorry

/-- **G1b** (absolute irreducibility). A checked certificate makes `Yⁿ − a` irreducible over
`C(x)` for every algebraically closed `C` of characteristic 0. -/
theorem checkParam_irreducible {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    Irreducible (Polynomial.X ^ inp.n - Polynomial.C (emb C 0 inp.a)) := sorry

/-- **G11** (the meaning lemma). With a checked certificate, a source expression written in `t`
is, in every realization, the source expression evaluated in `x` and `y`. -/
theorem toT_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (R : OrigRealization inp C L) {e : XYExpr} {v : Lvl inp.m} (he : toT c inp.m e = some v) :
    R.ρ v = R.srcVal e := sorry

/-- **G12** (the stored problem is the source). With both checks, the stored integrand is the
source integrand, and each stored step argument is its source argument, in every realization. -/
theorem checkSrc_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L) :
    R.ρ inp.f = R.srcVal inp.src.f ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i]? = some s →
      (argsTop inp.T)[i]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg := sorry

/-- **G2** (generic: scaling the derivation by a unit). -/
theorem hasElementaryIntegral_scale_iff {F : Type u} [Field F] [Differential F]
    {w : F} (hw : w ≠ 0) (f : F) :
    (HasElementaryIntegral F f ↔ HasElementaryIntegral (Scaled F w) (Scaled.of (w * f))) ∧
    (HasElementaryIntegralAnyConstants F f ↔
      HasElementaryIntegralAnyConstants (Scaled F w) (Scaled.of (w * f))) := sorry

/-- **G4a.** With both checks, a realization is a v1 realization of the stored tower in
`Scaled L w`. -/
def OrigRealization.toRealization {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) :
    Realization inp.T C (Scaled L (R.w c)) := sorry

/-- **G4a′.** `toRealization` is `ρ` (same embedding, new derivation). -/
theorem toRealization_ρ {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) (g : Lvl inp.m) :
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) := sorry

/-- **G4 (the answer-correspondence theorem, the lead's decision 2).** The source integrand,
evaluated in `x` and `y`, has an elementary integral iff the transformed one does, in the
transformed realization; with and without new constants. -/
theorem rischG0_answer_iff {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L) :
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOf inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOf inp c))) := sorry

/-- **G3** (soundness), for every producer. -/
theorem rischG0_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) : (rischG0With prod inp).Holds R := sorry

/-- **G3b** (`unknown`, transported): if no cited question holds, the source integrand is not
elementary. The questions are about the transformed problem `(T, gOf inp c)`, computed from the
problem and the witness (unique by G8). -/
theorem rischG0_unknown_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischG0With prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (R : OrigRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) := sorry

/-- **G5** (non-vacuity): with both checks and a regular tower, realizations exist over every
algebraically closed `C` of characteristic 0. -/
theorem exists_origRealization {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L) := sorry

/-- **G6** (totality, inherited): never `notYetImplemented` or `internalError`; never
`unknown` on a log tower. -/
theorem rischG0_ne_internal (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (h : rischG0With prod inp = .answer c hc hs r) :
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) := sorry

/-- **G7** (pass-through): the answer is the solver's answer on the computed transformed
problem, unchanged, for every solver and producer. -/
theorem rischG0Core_answer (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (h : rischG0Core solve prod inp = .answer c hc hs r) :
    prod inp = some c ∧ r = solve inp.T (gOf inp c) := sorry

/-- **G8** (witness uniqueness, rule 9c): two checked certificates are equal, so the
transformed sub-problem does not depend on the witness. -/
theorem checkParam_unique {inp : G0Input} {c₁ c₂ : ParamCert}
    (h₁ : checkParam inp c₁ = true) (h₂ : checkParam inp c₂ = true) : c₁ = c₂ := sorry

/-- **G9** (refusals are exactly the producer's or the front end's failure; no claim about the
integrand). -/
theorem rischG0_refused_iff (prod : G0Input → Option ParamCert) (inp : G0Input) :
    (rischG0With prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0With prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = false) ∧
    (rischG0With prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = true ∧ checkSrc inp c = false) := sorry

/-- **G10** (log towers, the combined headline): with both checks on a regular log tower,
realizations exist, the answer holds in each, and it is never `unknown`. -/
theorem rischG0_correct_logTower (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (hp : prod inp = some c) (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : OrigRealization inp C L),
      (rischG0With prod inp).Holds R) ∧
    ∀ r, rischG0With prod inp ≠ .answer c hc hs (.unknown r) := sorry

end Risch.G0
```

## Appendix B: the tests (`~/scratch/adr9/v3/Tests.lean`, verbatim)

Compiled with the draft as `DraftTests.lean` (`{ cat Draft.lean; tail -n +2 Tests.lean; }`).

```lean
import Draft
/-! ADR 0009 draft v3 checklist tests (scratch; compiled with the draft as `DraftTests.lean`). -/
namespace Risch.G0.Test
open Risch Risch.Run Risch.G0
open scoped Differential

local notation "x" => Lvl.x 0
abbrev t : Lvl 0 := Lvl.x 0   -- level 0's variable, read as `t` in certificates

/-- A radical-only input (no tower; the source integrand is `1`, stored as `1`). -/
def inp (n : ℕ) (a : Lvl 0) (coord : List (Lvl 0)) : G0Input :=
  ⟨n, a, coord, ⟨[], .rat 1⟩, 0, .base, 1⟩

/-! ## D3: honest certificates (non-vacuity; honest-input controls for the reject exit) -/
-- y² = x, t = y: x = t², y = t
#guard checkParam (inp 2 x [0, 1]) ⟨t ^ 2, t⟩
-- y² = x² + 1, t = x + y: x = (t² − 1)/(2t), y = (t² + 1)/(2t)
#guard checkParam (inp 2 (x ^ 2 + 1) [x, 1]) ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩
-- y³ = x/(x − 1), t = y: x = t³/(t³ − 1)
#guard checkParam (inp 3 (x / (x - 1)) [0, 1]) ⟨t ^ 3 / (t ^ 3 - 1), t⟩
-- y² = 3x + 5 (R-exp-345), t = y: x = (t² − 5)/3
#guard checkParam (inp 2 (3 * x + 5) [0, 1]) ⟨(t ^ 2 - 5) / 3, t⟩
-- n = 1 (a vacuous radical y = x² + 1), t = x
#guard checkParam (inp 1 (x ^ 2 + 1) [x]) ⟨t, t ^ 2 + 1⟩
-- the coordinate t = 2y is a different problem with its own honest certificate
#guard checkParam (inp 2 x [0, 2]) ⟨t ^ 2 / 4, t / 2⟩
-- degenerate but honest: n = 1, a = 0 (y = 0), t = x
#guard checkParam (inp 1 0 [x]) ⟨t, 0⟩
-- a trailing zero in the coordinate: the same problem, accepted
#guard checkParam (inp 2 x [0, 1, 0]) ⟨t ^ 2, t⟩

/-! ## D3: forgeries (rule 9b); each must be rejected -/
-- zero witnesses
#guard !checkParam (inp 1 0 [x]) ⟨0, 0⟩
#guard !checkParam (inp 2 x [0, 1]) ⟨0, 0⟩
-- wrong coordinate value: Y = −t
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 2, -t⟩
-- degree 4 with Y = t² (Yⁿ = a(X) holds, coord fails)
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 4, t ^ 2⟩
-- the problem's coordinate t = 2y with the t = y certificate
#guard !checkParam (inp 2 x [0, 2]) ⟨t ^ 2, t⟩
-- empty coordinate
#guard !checkParam (inp 2 x []) ⟨t ^ 2, t⟩
-- a = 0, n = 2: Y = 0, and no X of degree 2 makes c₀(X) = t
#guard !checkParam (inp 2 0 [x]) ⟨t, 0⟩
-- a reparametrization (t ↦ 1/t) of an honest certificate
#guard !checkParam (inp 2 x [0, 1]) ⟨1 / t ^ 2, 1 / t⟩
-- a coordinate that does not generate (t = x + y, y² = x): nearest candidates
#guard !checkParam (inp 2 x [x, 1]) ⟨t ^ 2, t⟩
#guard !checkParam (inp 2 x [x, 1]) ⟨t, t⟩
-- a coordinate with a y-power ≥ n
#guard !checkParam (inp 2 x [0, 0, 1]) ⟨t, t⟩
-- a constant radicand (y³ = 2)
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noRad` (review R4)
#guard !checkParam (inp 3 2 [0, 1]) ⟨t ^ 3, t⟩

/-! ## D3: load-bearing clauses (forgeries that pass every check but one) -/
-- degree: y² = x² is geometrically reducible (y = ±x). X = Y = t passes the other checks.
#guard !checkParam (inp 2 (x ^ 2) [0, 1]) ⟨t, t⟩
#guard decide (t ^ 2 = subst t (x ^ 2)) && decide (evalCoord [0, 1] t t = x) && decide (degX t ≠ 2)
-- 1 ≤ n: n = 0, a = 1, constant X: Y⁰ = 1 = a(X), coord(X, Y) = t, deg X = 0 = n.
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noN` (review R4)
#guard !checkParam (inp 0 1 [0, 1]) ⟨5, t⟩
#guard decide (t ^ 0 = subst 5 (1 : Lvl 0)) && decide (evalCoord [0, 1] 5 t = x) && decide (degX 5 = 0)
-- the hazard the degree clause blocks: substituting a constant into a pole gives 0
#guard decide (subst 1 (1 / (x - 1)) = 0)

/-! ## The run: tags -/
def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"

#guard tag (rischG0With (fun _ => none) (inp 2 x [0, 1])) == "refused:noCertificate"
#guard tag (rischG0With (fun _ => some ⟨t ^ 4, t ^ 2⟩) (inp 2 x [0, 1])) == "refused:certificateRejected"

/-! ## Source expressions -/
open XYExpr in
/-- `x/y` etc. as source expressions. -/
abbrev X' := XYExpr.x
abbrev Y' := XYExpr.y
abbrev G (i : ℕ) := XYExpr.gen i
instance : Add XYExpr := ⟨.add⟩
instance : Mul XYExpr := ⟨.mul⟩
instance : Neg XYExpr := ⟨.neg⟩
instance : Sub XYExpr := ⟨fun a b => .add a (.neg b)⟩
instance : OfNat XYExpr n := ⟨.rat n⟩
def inv' (e : XYExpr) : XYExpr := .inv e

/-! ## Path tests (end to end, through v1's `risch`). The certificate is hand-supplied: a
stand-in for S3's producer (checklist item 6). -/
-- R-exp-345: ∫ exp(√(3x+5)) dx. Source: θ₀ = exp(y), f = θ₀. Stored: ℚ(t)(e^t), f = e^t.
def P345 : G0Input := ⟨2, 3 * x + 5, [0, 1], ⟨[⟨.exp, Y'⟩], G 0⟩,
  1, Tower.base.snoc (.exp (Lvl.x 0)), Lvl.t 0⟩
#guard checkSrc P345 ⟨(t ^ 2 - 5) / 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345) == "integral"
-- ∫ eˣ/√x dx. Source: θ₀ = exp(x), f = θ₀/y. Stored: ℚ(t)(e^{t²}), f = e^{t²}/t.
def PGauss : G0Input := ⟨2, x, [0, 1], ⟨[⟨.exp, X'⟩], G 0 * inv' Y'⟩,
  1, Tower.base.snoc (.exp (Lvl.x 0 ^ 2)), Lvl.t 0 / Lvl.up (Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGauss) == "notElementary"
-- ∫ √(x²+1) dx, t = x + y: source f = y; stored f = Y(t) = (t²+1)/(2t)
def PSqrt : G0Input := ⟨2, x ^ 2 + 1, [x, 1], ⟨[], Y'⟩, 0, .base,
  (Lvl.x 0 ^ 2 + 1) / (2 * Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩) PSqrt) == "integral"
-- R-log-468: ∫ x^{1/3} log x dx. y³ = x, t = y. Source: θ₀ = log(x), f = y·θ₀.
-- Stored literally (no rewriting): ℚ(t)(log(t³)), f = t·θ₀. (Draft v1 stored log t, f = 3tθ.)
def P468 : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, X'⟩], Y' * G 0⟩,
  1, Tower.base.snoc (.log (Lvl.x 0 ^ 3) (by simp [Lvl.x_ne_zero])), Lvl.up (Lvl.x 0) * Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468) == "integral"
-- an irregular stored tower (ℚ(t)(log 1)): v1's `invalidTower`, passed through
def PInv : G0Input := ⟨2, x, [0, 1], ⟨[⟨.log, 1⟩], G 0⟩,
  1, Tower.base.snoc (.log 1 one_ne_zero), Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PInv) == "invalidTower"
-- the zero integrand
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) ⟨2, x, [0, 1], ⟨[], 0⟩, 0, .base, 0⟩) == "integral"
-- R-log-524 and R-log-225 (rubi_expected: notElementary; review F2)
def P524 : G0Input := ⟨2, x, [0, 1], ⟨[⟨.log, 1 + Y' - X'⟩], G 0 * inv' X'⟩,
  1, Tower.base.snoc (.log (1 + t - t ^ 2) (by decide +kernel)), Lvl.t 0 / Lvl.up (t ^ 2)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) P524) == "notElementary"
def X225 : Lvl 0 := t ^ 2 / (2 * t - 1)
def P225 : G0Input := ⟨2, x ^ 2 - x, [x, 1], ⟨[⟨.log, 4 * X' + 4 * Y' - 1⟩], G 0 * inv' X'⟩,
  1, Tower.base.snoc (.log (4 * t - 1) (by decide +kernel)), Lvl.t 0 / Lvl.up X225⟩
#guard tag (rischG0With (fun _ => some ⟨X225, (t ^ 2 - t) / (2 * t - 1)⟩) P225) == "notElementary"

/-! ## D3a: the source check (review F1) -/
-- honest controls: every path input passes
#guard checkSrc PGauss ⟨t ^ 2, t⟩ && checkSrc PSqrt ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩
#guard checkSrc P468 ⟨t ^ 3, t⟩ && checkSrc P524 ⟨t ^ 2, t⟩
-- a dropped factor in the STORED form: PGauss's source with stored f = e^{t²} (v1 answered
-- `integral`). The check catches disagreement between source and stored form only; the same bug
-- made in the source passes (documented limits, below).
def PGaussBug : G0Input := { PGauss with f := Lvl.t 0 }
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGaussBug) == "refused:sourceMismatch"
-- a rewritten step argument: R-log-468 with log x stored as 3·log t (draft v1's P468)
def P468v1 : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, X'⟩], Y' * G 0⟩,
  1, Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0)), Lvl.up (Lvl.x 0) * (3 * Lvl.t 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468v1) == "refused:sourceMismatch"
-- the log constant (review F1; the review's eˣ/x − eˣ/(x + log x − 3·log y) needs a depth-3
-- tower with division, about 4 min per guard, so the test uses its core): f = log x − 3·log y,
-- y³ = x, t = y. Analytically 0 for x > 0; formally a constant fixed by no step.
def LogSrc : Source := ⟨[⟨.log, X'⟩, ⟨.log, Y'⟩], G 0 - 3 * G 1⟩
-- (i) merged (log x ↦ 3·log t, one stored step, f = 0): refused
def PLogMerged : G0Input := ⟨3, x, [0, 1], LogSrc, 1,
  Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0)), 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) PLogMerged) == "refused:sourceMismatch"
-- (i′) merged with two steps, the first rewritten to log t: refused at step 0
def PLogMerged2 : G0Input := ⟨3, x, [0, 1], LogSrc, 2,
  (Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))).snoc
    (.log (Lvl.up (Lvl.x 0)) (by simp [Lvl.x_ne_zero])),
  Lvl.up (Lvl.t 0) - 3 * Lvl.t 1⟩
#guard !checkSrc PLogMerged2 ⟨t ^ 3, t⟩
-- (ii) literal: steps log(t³), log(t): passes the check; v1 finds the relation
def PLogLiteral : G0Input := ⟨3, x, [0, 1], LogSrc, 2,
  (Tower.base.snoc (.log (Lvl.x 0 ^ 3) (by simp [Lvl.x_ne_zero]))).snoc
    (.log (Lvl.up (Lvl.x 0)) (by simp [Lvl.x_ne_zero])),
  Lvl.up (Lvl.t 0) - 3 * Lvl.t 1⟩
#guard checkSrc PLogLiteral ⟨t ^ 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) PLogLiteral) == "invalidTower"
-- forgeries against checkSrc
-- a step argument that uses its own generator (θ₀ = exp(θ₀)): rejected by its value
#guard !checkSrc { P345 with src := ⟨[⟨.exp, G 0⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- honest: an argument that names its own generator and cancels it (exp(y + θ₀ − θ₀)) has the
-- stored value and is accepted, with the same meaning (review R3: only values are checked)
#guard checkSrc { P345 with src := ⟨[⟨.exp, Y' + G 0 - G 0⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- the wrong kind (log for exp)
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noKind` (review R4)
#guard !checkSrc { P345 with src := ⟨[⟨.log, Y'⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- too few source steps, and too many
#guard !checkSrc { P345 with src := ⟨[], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
#guard !checkSrc { P345 with src := ⟨[⟨.exp, Y'⟩, ⟨.exp, Y'⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- an inverse of zero in the source, stored f = 0
-- KEEP in Test/ (S4): the only guard that kills draft mutant `invNoZero` (review R4)
#guard !checkSrc ⟨2, x, [0, 1], ⟨[], inv' (X' - X')⟩, 0, .base, 0⟩ ⟨t ^ 2, t⟩
-- a generator index beyond the tower
#guard !checkSrc ⟨2, x, [0, 1], ⟨[], G 0⟩, 0, .base, 0⟩ ⟨t ^ 2, t⟩

/-! ## The documented limit: radical merges stay in the untrusted translation.
`√(x(x+1))` versus `x·√((x+1)/x)`, `y² = (x+1)/x`: the front end must refuse two radicands (S3).
If it merges anyway, both signs are consistent `XYExpr`s and both pass `checkSrc`; the answers
differ. The statements speak about the `XYExpr`, which is why the merge rule is a front-end rule. -/
def Xs : Lvl 0 := 1 / (t ^ 2 - 1)
def SignSrc (s : XYExpr) : Source :=
  ⟨[⟨.exp, X'⟩], G 0 * inv' X' - G 0 * inv' (X' + s * X' * Y' - X' * Y')⟩
def PSign (s : XYExpr) (f : Lvl 1) : G0Input :=
  ⟨2, (x + 1) / x, [0, 1], SignSrc s, 1, Tower.base.snoc (.exp Xs), f⟩
def fMinus : Lvl 1 := Lvl.t 0 / Lvl.up Xs - Lvl.t 0 / (Lvl.up Xs - 2 * Lvl.up Xs * Lvl.up t)
#guard checkSrc (PSign 1 0) ⟨Xs, t⟩ && checkSrc (PSign (-1) fMinus) ⟨Xs, t⟩
#guard tag (rischG0With (fun _ => some ⟨Xs, t⟩) (PSign 1 0)) == "integral"
#guard tag (rischG0With (fun _ => some ⟨Xs, t⟩) (PSign (-1) fMinus)) == "notElementary"

/-! ## Documented limits of the SymPy → source step (review R1). Each passes every check with
two different answers; front-end rule 1 (syntactic) and S3's numerical cross-check must refuse
them, and S3 keeps these inputs as the cross-check's negative controls. -/
-- (a) one radicand up to square factors: ∫ eˣ·(√(x³) − x·√x)/x² dx, y² = x. √(x³) = x·√x on
-- x > 0 and −x·√x on x < 0. Rule 1 refuses: `x³` and `x` are different base expressions.
def BrSrc (s : XYExpr) : Source := ⟨[⟨.exp, X'⟩], G 0 * (s * X' * Y' - X' * Y') * inv' (X' * X')⟩
def PBr (s : XYExpr) (f : Lvl 1) : G0Input := ⟨2, x, [0, 1], BrSrc s, 1, Tower.base.snoc (.exp (t ^ 2)), f⟩
#guard checkSrc (PBr 1 0) ⟨t ^ 2, t⟩ && checkSrc (PBr (-1) (-2 * Lvl.t 0 / Lvl.up t)) ⟨t ^ 2, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) (PBr 1 0)) == "integral"
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) (PBr (-1) (-2 * Lvl.t 0 / Lvl.up t))) == "notElementary"
-- (b) a dropped factor made in the SOURCE (∫ eˣ/√x written as ∫ eˣ): consistent, passes
def PGaussSrcBug : G0Input := ⟨2, x, [0, 1], ⟨[⟨.exp, X'⟩], G 0⟩,
  1, Tower.base.snoc (.exp (t ^ 2)), Lvl.t 0⟩
#guard checkSrc PGaussSrcBug ⟨t ^ 2, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGaussSrcBug) == "integral"
-- (b′) a step rewrite made in the SOURCE (log x written as 3·log y): passes
def P468SrcRw : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, Y'⟩], 3 * Y' * G 0⟩,
  1, Tower.base.snoc (.log t (by decide +kernel)), 3 * Lvl.up t * Lvl.t 0⟩
#guard checkSrc P468SrcRw ⟨t ^ 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468SrcRw) == "integral"

/-! ## `unknown`: pass-through with a constructed solver (review F4; no end-to-end input exists:
after ADR 0007, no recorded input makes `risch` answer `unknown`). -/
def fakeSolve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g
  | _, .snoc T (.exp b), _ => .unknown (.parametricLogDeriv [askAt T b 0 .degreeBound 0] (by simp))
  | _, _, _ => .unknown .notYetImplemented
#guard tag (rischG0Core fakeSolve (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345) == "unknown 1"
#guard tag (rischG0Core fakeSolve
  (fun _ => some ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩) PSqrt) == "unknown other"
-- refusals come before the solver: the constructed solver is not reached
#guard tag (rischG0Core fakeSolve (fun _ => some ⟨t ^ 2, t⟩) PGaussBug) == "refused:sourceMismatch"
#guard tag (rischG0Core fakeSolve (fun _ => none) P345) == "refused:noCertificate"
-- the cited question is about the stored tower's exp step (j = 0)
#guard match rischG0Core fakeSolve (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345 with
  | .answer _ _ _ (.unknown (.parametricLogDeriv [q] _)) => q.j == 0
  | _ => false

/-! ## D7: sanity tests for the `Scaled` instance (CLAUDE.md "When proposing a definition") -/
section
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩
-- t′ = 2 under the derivation 2·d/dt (not 1, and not 0)
#guard ((Scaled.of (w := (2 : Lvl 0)) t)′).val == 2
-- (t²)′ = 4t scaled, against 2t unscaled
#guard ((Scaled.of (w := (2 : Lvl 0)) (t ^ 2))′).val == 4 * t
#guard (t ^ 2)′ == 2 * t
-- a constant: 3′ = 0
#guard ((Scaled.of (w := (2 : Lvl 0)) (3 : Lvl 0))′).val == 0
-- w = t: (t)′ = t; w = 0: the zero derivation (why G2 needs w ≠ 0)
#guard ((Scaled.of (w := t) t)′).val == t
#guard ((Scaled.of (w := (0 : Lvl 0)) t)′).val == 0
end
-- misuse is a type error: a `Scaled` value cannot be read as an `L` (review F3)
/--
error: Application type mismatch: The argument
  { val := a }
has type
  Scaled L w
but is expected to have type
  L
in the application
  { val := a }′
-/
#guard_msgs in
example {L : Type} [Field L] [Differential L] (w a : L) : ((Scaled.of (w := w) a)′ : L) = a′ := rfl
end Risch.G0.Test
```

## Appendix C: commands run (2026-11-08)

All in `~/scratch/wt-adr9` (branch `adr9-g0q`). `.lake/packages` is symlinked from the shared
checkout; `.lake/build` is the v1 build (no `Risch/` change since).

- `lake build Risch`: "Build completed successfully (3014 jobs)".
- **No statement changed from v2.** A script extracted every `theorem … := sorry` block and
  `OrigRealization.toRealization`'s signature from `~/scratch/adr9/v2/Draft.lean` and
  `~/scratch/adr9/v3/Draft.lean`: 16 and 16, the same names, **changed: none**. `diff` of the two
  files' sections from "D4, D6: meaning" on shows only the removal of the `Algebra` instance, which
  moved to D7.
- `lake env lean ~/scratch/adr9/v3/Names.lean` (with `import Mathlib.FieldTheory.RatFunc.Luroth`):
  every name resolves: `Polynomial.algEquivOfTranscendental`, `Risch.deriv_eq_of_adjoin`,
  `Tower.D_unique`, `Lvl.adjoin_gens`, `RatFunc.Luroth.algEquiv`, `RatFunc.finrank_eq_max_natDegree`,
  `RatFunc.liftRingHom`, `RatFunc.liftAlgHom`, `Frac.toRFEquiv`, `Frac.toRFHom`.
- `lake env lean ~/scratch/adr9/v3/Synth.lean` (R8): `#synth CharZero (Scaled (Lvl 0) 1)`: "failed
  to synthesize"; `#synth Algebra ℚ (Scaled (Lvl 0) 1)`: `Scaled.instAlgebra 1`.
- `lake env lean ~/scratch/adr9/v3/Draft.lean`: exit 0, no errors, 16 `declaration uses 'sorry'`
  warnings (15 statements and G4a's definition).
- `lake env lean ~/scratch/adr9/v3/DraftTests.lean`: exit 0, no errors, the same 16 warnings, 13.9 s. 72 `#guard`s and one `#guard_msgs`
  pass.
- **Expectation mutants** (`emut/`): each is `DraftTests.lean` with one asserted single-occurrence
  replacement (two for Mut1) of an expected value. Every one fails, exit 1:

```
Mut1 exit=1 failing=2 other=0
Mut2 exit=1 failing=1 other=0
Mut3 exit=1 failing=1 other=0
Mut4 exit=1 failing=1 other=0
Mut5 exit=1 failing=1 other=0
Mut6 exit=1 failing=1 other=1
```

  (`Mut6`'s "other" line is the `#guard_msgs` diff quoting the expected error text.)
- **Draft mutants** (`dmut/`, review R4; `~/scratch/adr9/v3/mkdmut.py`): each is `DraftTests.lean`
  with an asserted single-occurrence replacement **in the draft part** (`scaledSq` changes the
  derivation and the two proof lines that restate it, so the instance still compiles). A mutant is
  killed when the tests fail; "other" counts errors that are not failing guards (0 everywhere, so
  each mutant compiles and only tests fail):

```
coordShift exit=1 failing=32 other=0
degNum exit=1 failing=2 other=0
genOff exit=1 failing=22 other=0
gNoScale exit=1 failing=2 other=0
invNoZero exit=1 failing=1 other=0
kindSwap exit=1 failing=9 other=0
noCoord exit=1 failing=5 other=0
noDeg exit=1 failing=2 other=0
noIntegrand exit=1 failing=4 other=0
noKind exit=1 failing=1 other=0
noLen exit=1 failing=2 other=0
noN exit=1 failing=1 other=0
noRad exit=1 failing=1 other=0
noStepArg exit=1 failing=2 other=0
scaledSq exit=1 failing=3 other=0
skipSrc exit=1 failing=4 other=0
yIsX exit=1 failing=21 other=0
```

  The mutants: `noN`, `noRad`, `noCoord`, `noDeg` (a `checkParam` clause removed); `degNum`
  (`degX` from the numerator only); `coordShift` (`evalCoord` with `Y^(i+1)`); `noLen`, `noKind`,
  `noStepArg`, `noIntegrand` (a `checkSrc` clause removed); `kindSwap` (`argsTop` labels log steps
  as exp); `invNoZero` (`toT` inverts zero); `yIsX` (`toT` maps `y` to `X`); `genOff` (`genAt`
  off by one); `gNoScale` (`gOf` without `X′`); `skipSrc` (`sourceMismatch` relabelled
  `certificateRejected`); `scaledSq` (`Scaled`'s derivation `w·w·D`).

  **Sole catchers** (a mutant killed by exactly one guard; marked "KEEP in Test/ (S4)" in Appendix
  B): `noRad` (`y³ = 2`), `noN` (the `n = 0` forgery), `noKind` (log for exp), `invNoZero` (an
  inverse of zero).
- `~/venvs/risch/bin/python -I ~/scratch/adr9/v3/expect24.py ~/scratch/wt-adr9 ~/scratch/exit/rubi`
  (unchanged from v2): 22 `integral`; `R-log-225: notElementary (presumed; CannotIntegrate)`,
  `R-log-524: notElementary (presumed; PolyLog)`.
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr9/v3/Draft.lean`:

```
ok   row a certificate is accepted whose `X, Y` do not invert `coord` in a realization: checkParam_sound
ok   row the radical is reducible (`y² = x²`), so `ℚ(x, y) ≠ ℚ(t)`: checkParam_irreducible, checkParam_sound
ok   row `n = 0` or constant `X`: the scale factor is `0`, or `x` is constant: checkParam_sound, exists_origRealization
ok   row **the stored integrand or tower is not the source** (the front end's two outputs disagree, e.g. a dropped factor in the stored form): checkSrc_sound, toT_sound, rischG0_sound
ok   row **the stored form rewrites a step argument** (fixing a log constant or an exp factor): checkSrc_sound, rischG0_refused_iff
ok   row a source expression's value is misread (inverse of zero, a generator out of range or used before its step): toT_sound, checkSrc_sound
ok   row the transferred realization changes constants or the derivation: toRealization_ρ, rischG0_answer_iff
ok   row the answer about `f·X′` is transferred wrongly to the source integrand: rischG0_answer_iff, hasElementaryIntegral_scale_iff, rischG0_sound
ok   row a statement uses `L`'s derivation where the scaled one is meant: hasElementaryIntegral_scale_iff, toRealization_ρ, Scaled
ok   row the sub-problem depends on the chosen witness (rule 9c): checkParam_unique, rischG0_unknown_sound
ok   row the solver's answer is altered on the way out: rischG0Core_answer
ok   row a refusal read as a claim, or confused with `unknown`: rischG0_refused_iff
ok   row no realization exists: exists_origRealization
ok   row internal errors pass through: rischG0_ne_internal
ok   row log towers answer `unknown`: rischG0_ne_internal, rischG0_correct_logTower
failure-site check passed (15 rows, draft /home/claude/scratch/adr9/v3/Draft.lean)
exit 0
```

  Negative control: `~/scratch/adr9/v3/AdrMut.md` replaces the cell of the row "the solver's
  answer is altered on the way out" with `risch_sound` (declared in `Risch/`, not in the draft):
  `FAIL row the solver's answer is altered on the way out: names no theorem/lemma of the draft; exit 1`.
- `scripts/ci_local/docs_only.sh $(git merge-base origin/main HEAD) HEAD`: see the commit report
  (the branch touches `notes/` only).

