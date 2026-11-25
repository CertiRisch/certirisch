# ADR 0028 amendment F: G0X's complete certificate (ADR 0011 amendment A's pattern)

- **Status:** v3, **signed off by the lead 2026-11-20** (below, verbatim), after the targeted
  independent review of v1 (`notes/reviews/2026-11-20-g0x-super.md`; M-1, L-1, N-1, N-2 resolved
  in v3).
- **Companion:** ADR 0019 amendment F (Super's complete certificate,
  `notes/decisions/0019-amendment-F-full-certificate.md`), drafted and to be built together on the
  same branch; both follow **ADR 0011 amendment A** (the Hyp family's even part, signed off and
  merged 2026-11-20, `7d5db22`), the pattern's owner.
- **Branch:** `g0x-super-v2` (`~/scratch/wt-g0x-super-v2`), from `g0x-super-even` at `702db6d3`
  (v1, filed as ADR 0011 amendment B; that branch stays at `702db6d3` for the review). `main`
  (`5f18bcc3`, amendment A landed) is merged in.
- **Form:** a library draft, as amendment A's build: the definitions and statements are in the
  library on the branch (`Risch/NLM/Defs.lean`, `Risch/NLM/EvenPart.lean`), and `lake build Risch`
  is green. Amendment A's build found its signature change (A-S1) only when the draft met the
  library; drafting in the library makes every such change visible now.
- **Amends:** ADR 0028's X9 (`G0XResult.Holds`), X-S7, X-S9, X-S10, and amendment R's RR3. The runs
  (`runG0X`, the routers) are unchanged.

## The lead's decisions (verbatim)

2026-11-20, deciding the follow-up (recorded in ADR 0011 amendment A, "Follow-up: G0X and
Super"): the route-family audit found that G0X leaves its rational remainder `w` (and Super its
`y⁰` component `a[0]`) as an integrand; do the fix as a follow-up after amendment A, in A's
pattern, with `R_exp_1295` (`w = 3/x`) as the motivating case.

2026-11-20, on the proposal (`~/scratch/g0x-super/PROPOSAL.md`, options (a)–(c) for G0X's `C`):

> G0X/Super: option (a), C with [CharZero C] in X9's meaning (A's pattern;
> record it as a signature change), Super as A; in the follow-up's draft,
> prove (ev x)′ = 1 from the Dη conjunct or flag it for review.

2026-11-20, on draft v1 (filed as ADR 0011 amendment B):

> Decisions: (1) hconst on X-S9/X-S10 provisionally, pending the
> review's confirmation it is required; (2) rename HoldsOdd to HoldsPre
> for G0X and Super (they have no odd part); (3) file as amendments to
> ADR 0028 (G0X) and Super's ADR, citing ADR 0011 amendment A as the
> pattern. A targeted independent review is starting.

2026-11-20, on the review (the sign-off):

> The review is in: apply it on g0x-super-v2 (not g0x-super-even). Copy
> ~/scratch/review-g0xsuper/REPORT.md verbatim into notes/reviews/ with
> the provenance check. M-1: drop hconst from X-S9 and X-S10 (adopt
> NoHconst.lean's proofs); remove the "provisional" note and the
> fallback; correct the false claim (C not constant ⇒ the amended X9
> can differ) wherever it appears, and turn the trust-base row into a
> control that X-S9 holds without hconst, or remove it. L-1: list the
> four further certificate changes (NLMChecks C10, C11; SupChecks lines
> 137, 139) and fix Test/SupChecks.lean:136's comment. The nits. Re-run
> the statement-check scripts, mutation and failure sites; then the
> trust-base changes are signed off, provided only the hconst-related
> copies and controls changed beyond what you listed. Record the
> sign-off, merge the amendments (docs-only, under the lock), and build,
> stopping before the gate only if anything else in the trust base
> changes.

## Changes from v1 (for the review, which started on v1)

- **Renamed** (decision 2): `G0XResult.HoldsOdd` → `HoldsPre`; `G0XResult.holds_iff_holdsOdd` →
  `holds_iff_holdsPre`; `integral_holdsOdd_reads`/`_forall` → `integral_holdsPre_reads`/`_forall`;
  `integral_holdsOdd` → `integral_holdsPre`; `runG0X_soundOdd` → `runG0X_soundPre`. Text and
  proofs otherwise unchanged (`47442bf3`).
- **Refiled** (decision 3): v1's single ADR, tests, statement check, script and mutation spec are
  split by owner ADR (`45125561`, mechanically, by `~/scratch/g0x-super/gen/split_v2.py`):
  `Test/Adr11B.lean` → `Test/Adr28F.lean` (G0X, 22 `#guard`s and the 2 proved tests) and
  `Test/Adr19F.lean` (Super, 13); `Test/Adr11BStatements.lean` → `Test/Adr28FStatements.lean` and
  `Test/Adr19FStatements.lean`; `scripts/test_adr11B_statements.py`'s 23 rows → 13 in
  `test_adr28F_statements.py` and 10 in `test_adr19F_statements.py`, unchanged;
  `0011B-mutants.json` → `0028F-mutants.json` and `0019F-mutants.json`, mutants unchanged.
  Docstrings now cite this amendment. The statement and definition IDs (D-G1, S-G0, …) are v1's.

## Changes in v3 (the review; `notes/reviews/2026-11-20-g0x-super.md`)

- **M-1: `hconst` dropped.** X-S9 and X-S10 are restated over the amended X9 with exactly their
  ADR 0028 v2 hypotheses; S-G1 and S-G3 drop `hconst` too (X-S9 is proved through S-G3, and an S-G3
  with `hconst` would keep the false claim). The proofs are the review's probe
  (`~/scratch/review-g0xsuper/NoHconst.lean`), adopted into `Risch/NLM/EvenPart.lean`: the new
  **S-G1a** `certVal_baseInt_charZero` (amendment A's S-E2 with no hypothesis on `C`'s
  derivatives) with its helpers `deriv_aeval_rat` and `deriv_eq_zero_of_isAlgebraic`. v1/v2's
  claim that for `C` not constant in `L` the amended X9 can differ from the pre-amendment body was
  **false**: `certVal C` reads `C` only at roots of `ℚ`-polynomials, which are algebraic over `ℚ`
  and so constant in every characteristic-0 differential field. It is corrected everywhere it
  appeared (decision 1, checklist item 2, the trust-base row, the first `test_adr28F` row's
  reason).
- **L-1:** the certificate-change table lists the further test runs (`NLMChecks` C10, C11 here;
  `SupChecks` lines 137, 139 in ADR 0019 amendment F, whose stale comment at line 136 is fixed).
- **N-1** (the Rubi number in the test header) was already fixed by the v2 split
  (`Test/Adr19F.lean` says 1182). **N-2** (decision 1's callers): the decision text is replaced.
- **Also fixed:** the v2 split wrote the new statement checks' script names in lower case
  (`test_adr28f_…`, `test_adr19f_…`) in their docstrings and in the scripts' scratch-directory
  prefix; corrected to the files' names. Not `hconst`-related, so reported for sign-off (below).

## Summary

- X9's `integral` clause read the certificate's identity as
  `e = (ρ v)′ + c₀·(ρ t)′/(ρ t) + ρ(w)`: the rational remainder `w ∈ ℚ(x)` was left as an
  integrand, so the answer named no antiderivative for it. Amended (D-G2), the identity is
  `e = G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ = (ρ v)′ + c₀·(ρ t)′/(ρ t) + (∫w)′`, with `∫w` ADR 0011
  amendment A's `baseInt w` (v1's `risch` on `ℚ(x)`) read by `certVal C` along `ρ ∘ up`.
- **Signature change:** X9 takes the constants `C` with `[Field C] [CharZero C] [Algebra C L]`, as
  `certVal` requires (option (a)). `IsAlgClosed C` is not needed by the meaning, only by its
  statements (amendment A's S-E2). The meaning changes only for `C` of characteristic `p`, which no
  realization uses (as amendment A's signature change).
- **The pre-amendment body is kept** as `G0XResult.HoldsPre`, verbatim, and the amended meaning is
  proved equivalent to it in every model (S-G3). X-S7 keeps its statement (it gains only
  the type change) and is proved from the old proof (`runG0X_soundPre`) and S-G3, as amendment A's
  H8/G3/M4.
- **The `Dη` claim is proved** (S-G0 `deriv_up_x`): a ring hom respecting `Dη` reads `x` with
  derivative 1, since `Dη (up x) = up (x′) = 1` (`Frac.derivation_C`, `Tower.D_base_x`). So S-E2
  applies to `ρ ∘ up` with no new hypothesis, and nothing is left to flag for review.
- **Certificates that change:** in the test files that reach a G0X answer, exactly one corpus
  certificate (`R_exp_1295`: `3·log x`), plus the inline control C4 of `Test/NLMChecks.lean`
  (`log x`; its test checks only the verdict). **No verdict changes** (the runs are untouched).

## Definitions (for sign-off)

All in the library on the branch; the Lean text is in the files named, pinned by
`Test/Adr28FStatements.lean`.

| | definition | where | content |
|---|---|---|---|
| D-G1 | `G0XFull`, `G0XFull.val`, `G0XResult.fullCert` | `Risch/NLM/Defs.lean` | `G0XFull = ⟨v, c₀, w, base : TowerIntegralCert Tower.base w⟩`; `val C ρ f = (ρ f.v)′ + f.c₀·logDeriv(ρ t) + certVal C (ρ.comp up) f.base`; `fullCert (.integral _ _ v c₀ w) = some ⟨v, c₀, w, baseInt w⟩`, `none` otherwise |
| D-G2 | `G0XResult.Holds` (X9, amended) | `Risch/NLM/Defs.lean` | type `{e} (C) [Field C] [CharZero C] [Algebra C L] (S) (X)`; the `integral` clause's last conjunct is `e.eval S X = G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩`; every other clause verbatim |
| — | `G0XResult.HoldsPre` | `Risch/NLM/Defs.lean` | X9 as signed off (ADR 0028 v2), verbatim |

Rule 9c: the complete certificate is a function of the answer alone (`baseInt w`: v1's `risch`
on the base tower, computed from the answer's `w`; `v`, `c₀`, `w` are the checked witnesses). No
producer supplies it.

## Statements (for sign-off)

| | statement | where | hypotheses beyond the section's |
|---|---|---|---|
| S-G0 | `deriv_up_x`: `(∀ g, ρ (Dη α β n g) = (ρ g)′) → ((ρ.comp up) x)′ = 1` | `Risch/NLM/EvenPart.lean` | none (no `C`) |
| S-G1a | `certVal_baseInt_charZero`: `(ev x)′ = 1 → certVal C ev (baseInt A) = ev A` (amendment A's S-E2 without `hconst`; helpers `deriv_aeval_rat`, `deriv_eq_zero_of_isAlgebraic`) | same | `(ev x)′ = 1` |
| S-G1 | `G0XFull.val_baseInt`: `G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ = (ρ v)′ + c₀·logDeriv(ρ t) + ρ (up w)` | same | `ρ` respects `Dη` |
| S-G3 | `G0XResult.holds_iff_holdsPre`: `r.Holds C S X ↔ r.HoldsPre S X` | same | none |
| S-G7b | `G0XResult.fullCert_val`: `r.Holds C S X → r.fullCert = some f → ∃ ρ, ρ x = X ∧ e.eval S X = G0XFull.val C ρ f` | same | none |
| S-G7c | `G0XResult.fullCert_isSome_iff`: `some` exactly on `integral` | same | none |
| X-S9 | `integral_holds_reads` (restated): amended X9 → the identity is `F` | same | none beyond ADR 0028 v2's (review M-1) |
| X-S10 | `integral_holds_forall` (restated): amended X9 → in every `Dη`-respecting `ρ'` reading `e` as `F`, `e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, baseInt w⟩` | same | none beyond ADR 0028 v2's (review M-1) |
| X-S7 | `runG0X_sound`: `(runG0X e).Holds C S X` | `Risch/NLM/SoundNE.lean` | unchanged (the type gains `C`) |
| RR3 | `Routed4.Holds`'s `.g0x r => r.Holds C S X` | `Risch/Route/Run4.lean` | `C` already in scope with `IsAlgClosed`, `CharZero` |

The pre-amendment X-S9/X-S10 remain, for `HoldsPre`, as `integral_holdsPre_reads` and
`integral_holdsPre_forall` (`Risch/NLM/Basic.lean`, the signed-off proofs verbatim); X-S7's old
proof as `runG0X_soundPre`; X-S7's `integral` case as `integral_holdsPre` (`Risch/NLM/Sound.lean`).

## Decisions (the lead, 2026-11-20)

1. **X-S9 and X-S10 keep their signed-off hypotheses** (no `hconst`; the review's M-1, the lead's
   sign-off). They change only in the meaning they read (the amended X9) and X-S10's conclusion.
2. **`HoldsPre`** names the pre-amendment body (G0X has no odd part; amendment A's Hyp families
   keep `HoldsOdd`).
3. **Placement:** this amendment of ADR 0028, with ADR 0019 amendment F for Super, both citing
   ADR 0011 amendment A as the pattern.

## Signed-off text this touches

| signed off | what changes | checked by |
|---|---|---|
| ADR 0028 X9 (`G0XResult.Holds`) | type (`C`, `[CharZero C]`) and the `integral` clause's last conjunct | `Test/Adr28FStatements.lean` (body and type pins) |
| ADR 0028 X-S7 (`runG0X_sound`) | `.Holds S X` → `.Holds C S X` | `Test/Adr28Statements.lean` (restated) |
| ADR 0028 X-S9, X-S10 | read the amended X9 (hypotheses unchanged); X-S10's conclusion is the complete certificate's identity | `Test/Adr28Statements.lean` (restated) |
| ADR 0028 amendment R RR3 (`Routed4.Holds`) | `.g0x r => r.Holds C S X` | `Test/Adr28RStatements.lean` (pin restated) |

Statement-check scripts (trust base): `scripts/test_adr28_statements.py`'s X-S7 rows' anchors
updated (`.Holds C S X`) and three rows added in the established pattern (X-S9 with `hconst` added
back, a weaker statement: v3, the review's M-1; X-S10 with the pre-amendment conclusion; X-S7 with
`HoldsPre`): 2 positive, 35 negative, pass.
`scripts/test_adr28R_statements.py`: the RR3 pin's and control C5's anchors updated: 3 positive, 24
negative, pass. New: `Test/Adr28FStatements.lean` and `scripts/test_adr28F_statements.py`
(below). Test changes: `Test/NLMChecks.lean`'s v1/v2 meaning controls (`HoldsV1`'s fallthrough
and F1′) now cite `HoldsPre` and `integral_holdsPre_reads`, their content unchanged; F1′ for the
amended X9 is `Test/Adr28F.lean`'s `holds_rejects_wrong_identity`.

## Certificate changes, measured (correcting the proposal)

Through the Lean entry point (`runG0X`) and `fullCert`, by `#guard`s in `Test/Adr28F.lean`:

| input | answer | `w` | complete certificate's base part |
|---|---|---|---|
| `R_exp_1295` (corpus) | `integral` | `3/x` | `3·log x` (`v = 0`, one log, `log x`) |
| `Test/NLMChecks.lean` C4, `D(x²√u) + 1/x` (inline) | `integral` | `1/x` | `log x` |
| `x + R_exp_1226` (constructed) | `integral` | `x` | `x²/2` |
| `R_exp_1226` (corpus) | `integral` | `0` | empty |
| `D(√u) + u′/u` (constructed) | `integral` | — | `c₀ = −2` carried |
| `Test/NLMChecks.lean:119` C10, `D(eˣ + 2√u)` (inline) | `integral` | polynomial, `≠ 0` | `v ≠ 0`, no logs (the review's L-1) |
| `Test/NLMChecks.lean:121` C11, `D((x−1)eˣ + x√u)` (inline) | `integral` | polynomial, `≠ 0` | `v ≠ 0`, no logs (the review's L-1) |
| `R_exp_1246` (corpus) | `notElementary` | — | none |
| `x` (refused) | refused | — | none |

**Correction.** The proposal (§4) said the only inline G0X inputs in the test files were
`NLMChecks.lean:209–212`. That was wrong: `NLMChecks`' honest-input controls C3–C5 are inline too,
and C4 has `w = 1/x`. Its `#guard` checks only the verdict, so no test expectation changes; it is
now a second `w ≠ 0` test. The proposal's scan of named constants is otherwise confirmed. **v1's
list was still incomplete** (the review's L-1, measured by instrumented copies of 13 test files):
`NLMChecks` C10 and C11 also have `w ≠ 0`; their tests check only the verdict, so no expectation
changes. `NLMChecks` C9 (`D(log u + 2√u)`) is another inline `c₀ ≠ 0` input (`c₀` is carried, no
base part). Across the whole exp/log corpus (260 entries), only `R_exp_1295` has `w ≠ 0`.

## Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c.** No new stage or checker; the complete certificate is computed from the answer
   (above). `baseInt` is ADR 0011 amendment A's (signed off).
2. **Degenerate settings.**
   - Characteristic `p`: excluded by `[CharZero C]` in the signature (option (a)); the meaning
     changes only for such `C`, which no realization uses.
   - `C` not constant in `L`: the amended X9 is still `HoldsPre` (S-G3 holds in every model):
     `certVal C` reads `C` only at roots of `ℚ`-polynomials, which are constant in `L`
     (`deriv_eq_zero_of_isAlgebraic`, S-G1a). v1/v2 claimed the opposite; that was false (the
     review's M-1).
   - The zero derivation on `L`: X9's `Dη` conjunct then forces `(ρ (up x))′ = 1 = 0`, impossible;
     the `integral` clause is unsatisfiable, in both bodies (unchanged).
   - `w = 0` (degenerate remainder): the empty certificate (`R_exp_1226`; `#guard`s).
   - Witness degeneracy: none new (no new witness).
3. **Honest-input controls.** No new reject exit; `fullCert = none` exactly off `integral`
   (S-G7c), with `#guard`s on `notElementary` and refused answers.
4. **No unstated signatures.** Every definition and statement is in the library and pinned.
5. **Path coverage.** Unchanged runs; the end-to-end test is the corpus entry `R_exp_1295` through
   `runG0X`.
6. **Stand-ins.** None.
7. **Failure-site table.**

| failure site | excluded by |
|---|---|
| `∫w` is not an antiderivative in the realization | `G0XFull.val_baseInt` (from ADR 0011 amendment A's `certVal_baseInt`) |
| the `Dη` conjunct does not give `x′ = 1` along `ρ ∘ up` | `deriv_up_x` |
| `C` is not constant in `L` (the derivation moves the roots `certVal` reads) | `deriv_eq_zero_of_isAlgebraic`, `certVal_baseInt_charZero` |
| the amended meaning is weaker or stronger than the signed-off one | `G0XResult.holds_iff_holdsPre` |
| an `integral` answer fails the amended meaning | `runG0X_sound` |
| a complete certificate's value is not the source | `G0XResult.fullCert_val` |
| a complete certificate is given off `integral` | `G0XResult.fullCert_isSome_iff` |
| the amended X9 does not read the certificate (a forgery satisfies it) | `integral_holds_reads`, `integral_holds_forall` |
| no realization exists (item 10) | unchanged: X9 is existential in the model's realization map, and the run's answers have one (`runG0X_sound`) |
| a verdict changes (rule 14) | `runG0X_sound` (the run is main's, unchanged) |

   `check_failure_sites.py` output: see "Commands run".

8. **Mutation table.** Spec `notes/decisions/0028F-mutants.json` (library draft: the 3 modules
   from `Risch/NLM/Defs.lean` to `Risch/NLM/EvenPart.lean`, computed by
   `~/scratch/g0x-super/gen/draftlist.py` as amendment A's 147; tests `Test/Adr28F.lean` and
   `Test/Adr28FStatements.lean`; 16 proofs `sorry`'d, rule 12).
   `python3 scripts/mutate_common.py notes/decisions/0028F-mutants.json --root . --strict-listings`
   (`nice -n 19`): **exit 0**; BASE 8.6 s; 6 of 6 caught, nothing listed; proofs-on: BASE 8.6 s,
   5 of 5 caught (v3; v2's run was the same apart from times and the 13 sorried proofs). Output: `notes/research/full-cert/mutation-run-0028F.txt`.

   | mutant | `#guard` failures | |
   |---|---|---|
   | G1 `fullCert` drops the base certificate | 6 | caught |
   | G2 `fullCert` none on `integral` | 13 | caught |
   | G3 `fullCert` reads `w` as 0 | 8 | caught |
   | G4 `fullCert` drops `v` | 5 | caught |
   | G5 `fullCert` drops `c₀` | 2 | caught |
   | G6 `fullCert` some off `integral` | 2 | caught |

   Proofs-on (caught by compile errors, the draft's proofs and the body pins): Q1 X9 leaves the
   remainder as an integrand; Q2 X9 drops the source equation; Q3 `G0XFull.val` drops `certVal`;
   Q4 its log sign; Q8 `HoldsPre` drops the remainder: 5 of 5.

   **Q2 re-checked (2026-11-25).** Q2 removes the source equation `e.eval S X = ρ P.F` from the
   signed-off X9 (`G0XResult.Holds`). Re-run on `main` at `3f591e27` with `--strict-listings`: exit
   0, 6 of 6 and 5 of 5 caught as above, and every verdict is this table's. Q2 is caught by 4
   compile errors. With Q2 applied, `lake build Risch.NLM.EvenPart` fails in two declarations:
   S-G3 `G0XResult.holds_iff_holdsPre` (twice) and `G0XResult.fullCert_val`.
   Outputs: `notes/research/sorry-helper-rerun/adr28F.out` and `adr28F_q2_proofs.out`.

   **v1's first run had a survivor here, G5**: no test input had `c₀ ≠ 0` (no corpus `integral`
   does: probed over the 16 entries). The constructed control `D(√u) + u′/u` (`c₀ = −2`) was
   added; the run above is with it.
9. **Corpus reach.** Measured through the Lean entry point (the table above).
10. **Non-vacuity.** As the failure-site row: unchanged.
11. **Routing conservativity.** No routing change. `Routed4.Holds` passes `C`;
    `Test/Route4Checks.lean` and `Test/Route4R2Checks.lean` compile unchanged (verdicts and routes).
12. **Negative controls are non-vacuous.** Each of `test_adr28F_statements.py`'s 15 controls fails
    at the line it perturbs (scratch check `~/scratch/g0x-super/gen/fail_sites2.py`, exit 0); the
    pre-amendment-body perturbation of X9 is equal to the amended body in every model (S-G3), so
    only the body pin catches it, which is what it tests. The rows adding `hconst` back (S-G1, S-G3
    here; X-S9 in `test_adr28_statements.py`) are true but weaker statements: they test that the
    library's statements are the stronger ones.
13. **Implementations of a level's questions.** Not applicable (no level questions).
14. **Statement check in `ci.yml`.** At build, with the `fullsuite.sh` step, in the same merge.

## Tests

- `Test/Adr28F.lean`: 22 `#guard`s (the table above; `chainPart`: the complete certificate's `v`,
  `c₀`, `w` are the answer's; `checkTowerIntegral` on `R_exp_1295`'s), and two proved tests (F1′
  for the amended X9; S-G0's computation on `Dη 1 1 2`). Narrow import (`Risch.NLM.EvenPart`):
  8 s.
- `Test/Adr28FStatements.lean`: 6 statement copies (`type_of%`, `#same_binders`), body pins of the
  amended X9 (every clause), `HoldsPre`, `fullCert` per constructor and `G0XFull.val`, and the types
  of X9 and `HoldsPre`. 3 s.
- `scripts/test_adr28F_statements.py`: 2 positive, 15 negative controls, pass (v2's 13, with
  S-G3's row inverted and two added: S-G1 with `hconst` added back, S-G1a without `x′ = 1`).
- Changed (above): `Test/Adr28Statements.lean`, `Test/Adr28RStatements.lean`,
  `Test/NLMChecks.lean`; all compile.

## Build plan (after sign-off and review; together with ADR 0019 amendment F)

- **F-b1:** `main` merged into the branch (done at `5f18bcc3`; again before the gate if it moves).
- **F-b2:** lemma-map rows `RISCH-0028-k` onward (and `RISCH-0019-k` for the companion);
  `fullsuite.sh` and `ci.yml` lines for `test_adr28F_statements.py` and `test_adr19F_statements.py`
  (item 14), with the four CI self-tests; a pointer line in ADR 0028 (and in ADR 0011 amendment A's
  "Follow-up" section); README's G0X paragraph (amendment A's L-3 text: "still left as an
  integrand") updated.
- **F-b3:** the full `Test/` run; `run_route5_corpus.py` in full (the merge touches `Risch/Route/`);
  the gate.
- **Stop triggers.** F-S1: a citation of X9 that does not have `CharZero C` in context (none found:
  `lake build Risch` is green). F-S2: any verdict change (none: the runs are untouched).

## Commands run (2026-11-20, on `g0x-super-v2`, v3)

- `lake build Risch`: exit 0 (4814 jobs).
- `lake env lean` on `Test/Adr28F.lean`, `Test/Adr28FStatements.lean`, `Test/Adr28Statements.lean`,
  `Test/Adr28RStatements.lean`, `Test/NLMChecks.lean`, `Test/Adr11A.lean`,
  `Test/Adr11AStatements.lean`: all exit 0. (v1 also recompiled, unchanged:
  `Test/Adr31RStatements.lean`, `Test/Route4Checks.lean`, `Test/Route4R2Checks.lean`.)
- `python3 scripts/test_adr28F_statements.py`: passed (2 positive, 15 negative controls).
- `python3 scripts/test_adr11A_statements.py`: passed (2 positive, 19 negative controls; unchanged).
- `python3 scripts/test_adr28_statements.py`: passed (2 positive, 35 negative controls).
- `python3 scripts/test_adr28R_statements.py`: passed (3 positive, 24 negative controls).
- `python3 ~/scratch/g0x-super/gen/fail_sites2.py scripts/test_adr28F_statements.py`: 15 of 15 ok,
  exit 0.
- The mutation run above: exit 0.
- `python3 scripts/check_failure_sites.py notes/decisions/0028-amendment-F-full-certificate.md
  --section "Pre-sign-off checklist (CLAUDE.md)" --draft <concatenation of
  Risch/NLM/EvenPart.lean, Risch/NLM/SoundNE.lean>`: exit 0, "failure-site check passed (10 rows …)" (v2: 9 rows; v3 adds the `C`-not-constant row).
