# ADR 0011 amendment B: G0X's and Super's complete certificates (amendment A's pattern)

- **Status:** draft v1, 2026-11-20, for the lead's sign-off (definitions, statements, trust base).
  Not for merge before sign-off and an independent review.
- **Branch:** `g0x-super-even` (`~/scratch/wt-g0x-super`), from `adr11A-build` (amendment A built,
  in the gate when this was drafted). It will be merged onto `main` after amendment A lands.
- **Form:** a library draft, as amendment A's build: the definitions and statements are in the
  library on the branch (`Risch/NLM/Defs.lean`, `Risch/NLM/EvenPart.lean`, `Risch/Super/Defs.lean`,
  `Risch/Super/EvenPart.lean`), and `lake build Risch` is green. Amendment A's build found its
  signature change (A-S1) only when the draft met the library; drafting in the library makes every
  such change visible now.
- **Amends:** ADR 0028's X9 (`G0XResult.Holds`), its X-S7, X-S9, X-S10 and amendment R's RR3;
  ADR 0019's E7′ (`SupResult.Holds`). The runs (`runG0X`, `rischSup`, the routers) are unchanged.

## The lead's decisions (verbatim)

2026-11-20, deciding the follow-up (recorded in amendment A's ADR, "Follow-up: G0X and Super"):
the route-family audit found that G0X leaves its rational remainder `w` and Super its `y⁰`
component `a[0]` as integrands; do the fix as a follow-up after amendment A, in A's pattern, with
`R_exp_1295` (`w = 3/x`) as the motivating case.

2026-11-20, on the proposal (`~/scratch/g0x-super/PROPOSAL.md`, options (a)–(c) for G0X's `C`):

> G0X/Super: option (a), C with [CharZero C] in X9's meaning (A's pattern;
> record it as a signature change), Super as A; in the follow-up's draft,
> prove (ev x)′ = 1 from the Dη conjunct or flag it for review.

## Summary

- **G0X.** X9's `integral` clause read the certificate's identity as
  `e = (ρ v)′ + c₀·(ρ t)′/(ρ t) + ρ(w)`: the rational remainder `w ∈ ℚ(x)` was left as an
  integrand, so the answer named no antiderivative for it. Amended (D-G2), the identity is
  `e = G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ = (ρ v)′ + c₀·(ρ t)′/(ρ t) + (∫w)′`, with `∫w` amendment
  A's `baseInt w` (v1's `risch` on `ℚ(x)`) read by `certVal C` along `ρ ∘ up`. **Signature change:**
  X9 takes the constants `C` with `[Field C] [CharZero C] [Algebra C L]`, as `certVal` requires
  (option (a)). `IsAlgClosed C` is not needed by the meaning, only by its statements (S-E2).
- **Super.** E7′'s `integral` clause read `srcVal = ev(a₀) + (Σ_k (h_k + b_k)·y^k)′`. Amended (D-S2),
  `srcVal = SupFull.val R (SupFull.ofCert inp c) = (∫a₀)′ + (Σ_k (h_k + b_k)·y^k)′`. **Signature
  change:** E7′ takes `[CharZero C]` (its realization already carries `C`).
- **The pre-amendment bodies are kept** as `G0XResult.HoldsPre` and `SupResult.HoldsPre`, verbatim,
  and the amended meanings are proved equivalent to them: S-G3 (G0X, for `C` constant in `L`) and
  S-S3 (Super, in every realization). The soundness theorems keep their statements (X-S7 gains only
  the type change; H8′'s text is unchanged) and are proved from the old proofs (`runG0X_soundPre`,
  `rischSup_soundPre`) and S-G3/S-S3, as amendment A's H8/G3/M4.
- **The `Dη` claim is proved** (S-G0 `deriv_up_x`): a ring hom respecting `Dη` reads `x` with
  derivative 1, since `Dη (up x) = up (x′) = 1` (`Frac.derivation_C`, `Tower.D_base_x`). So S-E2
  applies to `ρ ∘ up` with no new hypothesis, and nothing is left to flag for review.
- **Certificates that change:** in the test files that reach a G0X answer, exactly one corpus
  certificate (`R_exp_1295`: `3·log x`), plus the inline control C4 of `Test/NLMChecks.lean`
  (`log x`; its test checks only the verdict); no Super corpus certificate (every corpus `integral`
  has `a[0] = 0`). **No verdict changes** (the runs are untouched).

## Definitions (for sign-off)

All in the library on the branch; the Lean text is in the files named, pinned by
`Test/Adr11BStatements.lean`.

| | definition | where | content |
|---|---|---|---|
| D-G1 | `G0XFull`, `G0XFull.val`, `G0XResult.fullCert` | `Risch/NLM/Defs.lean` | `G0XFull = ⟨v, c₀, w, base : TowerIntegralCert Tower.base w⟩`; `val C ρ f = (ρ f.v)′ + f.c₀·logDeriv(ρ t) + certVal C (ρ.comp up) f.base`; `fullCert (.integral _ _ v c₀ w) = some ⟨v, c₀, w, baseInt w⟩`, `none` otherwise |
| D-G2 | `G0XResult.Holds` (X9, amended) | `Risch/NLM/Defs.lean` | type `{e} (C) [Field C] [CharZero C] [Algebra C L] (S) (X)`; the `integral` clause's last conjunct is `e.eval S X = G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩`; every other clause verbatim |
| — | `G0XResult.HoldsPre` | `Risch/NLM/Defs.lean` | X9 as signed off (ADR 0028 v2), verbatim |
| D-S1 | `SupFull`, `SupFull.val`, `SupFull.ofCert`, `SupResult.fullCert` | `Risch/Super/Defs.lean` | `SupFull inp = ⟨base : TowerIntegralCert Tower.base (a.getD 0 0), coeffs : List (ℕ × ℚ(x))⟩`; `val R f = certVal C R.ev f.base + (Σ c·y^k)′`; `ofCert inp c = ⟨baseInt (a.getD 0 0), ks.map (k, h_k + b_k)⟩`; `fullCert (.integral c _) = some (ofCert inp c)`, `none` otherwise |
| D-S2 | `SupResult.Holds` (E7′, amended) | `Risch/Super/Defs.lean` | gains `[CharZero C]`; `integral`: `hasGen = false ∧ srcVal = SupFull.val R (SupFull.ofCert inp c)`; other clauses verbatim |
| — | `SupResult.HoldsPre` | `Risch/Super/Defs.lean` | E7′ as signed off (ADR 0019), verbatim |

Rule 9c: the complete certificates are functions of the answer alone (`baseInt w`, `baseInt a₀`:
v1's `risch` on the base tower, computed from the answer's `w` or the input's `a₀`; the
coefficients are the checked witnesses). No producer supplies them.

## Statements (for sign-off)

| | statement | where | hypotheses beyond the section's |
|---|---|---|---|
| S-G0 | `deriv_up_x`: `(∀ g, ρ (Dη α β n g) = (ρ g)′) → ((ρ.comp up) x)′ = 1` | `Risch/NLM/EvenPart.lean` | none (no `C`) |
| S-G1 | `G0XFull.val_baseInt`: `G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ = (ρ v)′ + c₀·logDeriv(ρ t) + ρ (up w)` | same | `hconst`, `ρ` respects `Dη` |
| S-G3 | `G0XResult.holds_iff_holdsPre`: `r.Holds C S X ↔ r.HoldsPre S X` | same | `hconst` |
| S-G7b | `G0XResult.fullCert_val`: `r.Holds C S X → r.fullCert = some f → ∃ ρ, ρ x = X ∧ e.eval S X = G0XFull.val C ρ f` | same | none |
| S-G7c | `G0XResult.fullCert_isSome_iff`: `some` exactly on `integral` | same | none |
| X-S9 | `integral_holds_reads` (restated): amended X9 → the identity is `F` | same | **`hconst` (new)** |
| X-S10 | `integral_holds_forall` (restated): amended X9 → in every `Dη`-respecting `ρ'` reading `e` as `F`, `e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, baseInt w⟩` | same | **`hconst` (new)** |
| X-S7 | `runG0X_sound`: `(runG0X e).Holds C S X` | `Risch/NLM/SoundNE.lean` | unchanged (the type gains `C`) |
| RR3 | `Routed4.Holds`'s `.g0x r => r.Holds C S X` | `Risch/Route/Run4.lean` | `C` already in scope with `IsAlgClosed`, `CharZero` |
| S-S1 | `SupFull.val_ofCert`: `val R (ofCert inp c) = ev a₀ + (antideriv c)′` | `Risch/Super/EvenPart.lean` | none (the realization carries `x′ = 1` and `const`) |
| S-S3 | `SupResult.holds_iff_holdsPre`: `r.Holds R ↔ r.HoldsPre R` | same | none |
| S-S7b | `SupResult.fullCert_val`: `r.Holds R → r.fullCert = some f → srcVal = val R f` | same | none |
| S-S7c | `SupResult.fullCert_isSome_iff` | same | none |
| H8′ | `rischSup_sound`: `(rischSup prod inp).Holds R` | `Risch/Super/Sound.lean` | unchanged text (its context already has `CharZero C`) |

The pre-amendment X-S9/X-S10 remain, for `HoldsPre`, as `integral_holdsPre_reads` and
`integral_holdsPre_forall` (`Risch/NLM/Basic.lean`, the signed-off proofs verbatim); X-S7's old
proof as `runG0X_soundPre`; H8′'s as `rischSup_soundPre`; X-S7's `integral` case as
`integral_holdsPre` (`Risch/NLM/Sound.lean`).

## Decisions for the lead

1. **X-S9 and X-S10 gain `hconst`.** Without it the amended X9 does not read the certificate: if
   `C` is not constant in `L`, `certVal C` of `∫w` need not be `w`, and the identity no longer
   pins the certificate. Proposed: restate them over the amended X9 with
   `(hconst : ∀ c : C, (algebraMap C L c)′ = 0)` (drafted; their purpose, that the meaning reads
   the certificate, is about the amended meaning). Alternative: keep them about `HoldsPre` only
   (`integral_holdsPre_reads`/`_forall`, already proved), and state nothing new. Every caller
   (`runG0X_sound`, `Routed4`'s soundness) has `hconst`.
2. **`HoldsPre` as the name** of the pre-amendment bodies for G0X and Super, as amendment A's
   (there it named the odd part). For G0X the kept body leaves the *remainder* as an integrand and
   for Super the *`y⁰` component*. Proposed: keep `HoldsPre` for one pattern across the families;
   alternative `HoldsPre`.
3. **Placement:** as ADR 0011 amendment B (the pattern's owner), not as amendments to ADRs 0028
   and 0019. It amends their meanings; their ADRs get a pointer line at build.

## Signed-off text this touches

| signed off | what changes | checked by |
|---|---|---|
| ADR 0028 X9 (`G0XResult.Holds`) | type (`C`, `[CharZero C]`) and the `integral` clause's last conjunct | `Test/Adr11BStatements.lean` (body and type pins) |
| ADR 0028 X-S7 (`runG0X_sound`) | `.Holds S X` → `.Holds C S X` | `Test/Adr28Statements.lean` (restated) |
| ADR 0028 X-S9, X-S10 | `hconst` added; X-S10's conclusion is the complete certificate's identity | `Test/Adr28Statements.lean` (restated) |
| ADR 0028 amendment R RR3 (`Routed4.Holds`) | `.g0x r => r.Holds C S X` | `Test/Adr28RStatements.lean` (pin restated) |
| ADR 0019 E7′ (`SupResult.Holds`) | type (`[CharZero C]`) and the `integral` clause | `Test/Adr11BStatements.lean` |
| ADR 0019 H8′ (`rischSup_sound`) | none in text; the type follows E7′ | `Test/SupSignedOff.lean` (unchanged, compiles) |

Statement-check scripts (trust base): `scripts/test_adr28_statements.py`'s X-S7 rows' anchors
updated (`.Holds C S X`) and three rows added in the established pattern (X-S9 without `hconst`,
X-S10 with the pre-amendment conclusion, X-S7 with `HoldsPre`): 2 positive, 35 negative, pass.
`scripts/test_adr28R_statements.py`: the RR3 pin's and control C5's anchors updated: 3 positive, 24
negative, pass. New: `Test/Adr11BStatements.lean` and `scripts/test_adr11B_statements.py`
(below). Test changes: `Test/NLMChecks.lean`'s v1/v2 meaning controls (`HoldsV1`'s fallthrough
and F1′) now cite `HoldsPre` and `integral_holdsPre_reads`, their content unchanged; F1′ for the
amended X9 is `Test/Adr11B.lean`'s `holds_rejects_wrong_identity`.

## Certificate changes, measured (correcting the proposal)

Through the Lean entry points (`runG0X`, `rischSup`) and `fullCert`, by `#guard`s in
`Test/Adr11B.lean`:

| input | answer | `w` / `a₀` | complete certificate's base part |
|---|---|---|---|
| `R_exp_1295` (corpus) | `integral` | `3/x` | `3·log x` (`v = 0`, one log, `log x`) |
| `Test/NLMChecks.lean` C4, `D(x²√u) + 1/x` (inline) | `integral` | `1/x` | `log x` |
| `x + R_exp_1226` (constructed) | `integral` | `x` | `x²/2` |
| `R_exp_1226` (corpus) | `integral` | `0` | empty |
| `R_exp_1246` (corpus) | `notElementary` | — | none |
| Rubi 1.3.2:1691 (Super) | `integral` | `0` | empty; coefficients `[(1, 0), (2, 3/4)]` (the signed-off ones) |
| `x + Rubi 1691`, `1/x + Rubi 1691` (constructed) | `integral` | `x`, `1/x` | `x²/2`, `log x` |
| Rubi 1.1.2.2:1182 (Super) | `notElementary 3` | — | none |

**Correction.** The proposal (§4) said the only inline G0X inputs in the test files were
`NLMChecks.lean:209–212`. That was wrong: `NLMChecks`' honest-input controls C3–C5 are inline too,
and C4 has `w = 1/x`. Its `#guard` checks only the verdict, so no test expectation changes; it is
now a second `w ≠ 0` test. The proposal's scan of named constants is otherwise confirmed.

## Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c.** No new stage or checker; the complete certificates are computed from the answer
   (above). `baseInt` is amendment A's (signed off).
2. **Degenerate settings.**
   - Characteristic `p`: excluded by `[CharZero C]` in the signature (option (a)); the meaning
     changes only for such `C`, which no realization uses (as A's signature change).
   - `C` not constant in `L`: the amended X9 can differ from `HoldsPre`; S-G3, X-S9, X-S10 take
     `hconst`. Super's realization carries `const`, so S-S3 needs nothing.
   - The zero derivation on `L`: X9's `Dη` conjunct then forces `(ρ (up x))′ = 1 = 0`, impossible;
     the `integral` clause is unsatisfiable, in both bodies (unchanged).
   - `w = 0`, `a₀ = 0` (degenerate remainders): the empty certificate (`R_exp_1226`, Rubi 1691;
     `#guard`s).
   - Witness degeneracy: none new (no new witness).
3. **Honest-input controls.** No new reject exit; `fullCert = none` exactly off `integral`
   (S-G7c, S-S7c), with `#guard`s on `notElementary` and refused answers.
4. **No unstated signatures.** Every definition and statement is in the library and pinned.
5. **Path coverage.** Unchanged runs; the end-to-end tests are corpus entries through `runG0X`
   (`R_exp_1295`) and through `rischSup` with the computed certificate (Rubi 1691).
6. **Stand-ins.** None.
7. **Failure-site table.**

| failure site | excluded by |
|---|---|
| `∫w` (`∫a₀`) is not an antiderivative in the realization | `G0XFull.val_baseInt`, `SupFull.val_ofCert` (from amendment A's `certVal_baseInt`) |
| the `Dη` conjunct does not give `x′ = 1` along `ρ ∘ up` | `deriv_up_x` |
| the amended meaning is weaker or stronger than the signed-off one | `G0XResult.holds_iff_holdsPre`, `SupResult.holds_iff_holdsPre` |
| an `integral` answer fails the amended meaning | `runG0X_sound`, `rischSup_sound` |
| a complete certificate's value is not the source | `G0XResult.fullCert_val`, `SupResult.fullCert_val` |
| a complete certificate is given off `integral` | `G0XResult.fullCert_isSome_iff`, `SupResult.fullCert_isSome_iff` |
| the amended X9 does not read the certificate (a forgery satisfies it) | `integral_holds_reads`, `integral_holds_forall` |
| no realization exists (item 10) | unchanged: X9 is existential in the model's realization map, and the run's answers have one (`runG0X_sound`); Super's realizations are ADR 0019's (`SupRealization` unchanged) |
| a verdict changes (rule 14) | `runG0X_sound`, `rischSup_sound` (the runs are main's, unchanged) |

   `check_failure_sites.py` output: see "Commands run".

8. **Mutation table.** Spec `notes/decisions/0011B-mutants.json` (library draft: the 5 modules
   from `Risch/Super/Defs.lean` to `Risch/NLM/EvenPart.lean`, computed as amendment A's 147;
   tests `Test/Adr11B.lean` and `Test/Adr11BStatements.lean`; 17 proofs `sorry`'d, rule 12).
   `python3 scripts/mutate_common.py notes/decisions/0011B-mutants.json --root . --strict-listings`
   (`nice -n 19`): **exit 0**; BASE 7.7 s; 12 of 12 caught, nothing listed; proofs-on: BASE 7.7 s,
   8 of 8 caught. Output: `notes/research/hyp-even-part/mutation-run-B.txt` (re-run after merging main at
   `5f18bcc3`, whose `mutate_common.py` cuts structure-instance proofs at their `where`: output
   identical apart from times).

   | mutant | `#guard` failures | |
   |---|---|---|
   | G1 G0X `fullCert` drops the base certificate | 6 | caught |
   | G2 G0X `fullCert` none on `integral` | 13 | caught |
   | G3 G0X `fullCert` reads `w` as 0 | 8 | caught |
   | G4 G0X `fullCert` drops `v` | 5 | caught |
   | G5 G0X `fullCert` drops `c₀` | 2 | caught |
   | G6 G0X `fullCert` some off `integral` | 2 | caught |
   | S1 Super `ofCert` drops the base certificate | 3 | caught |
   | S2 Super `ofCert` drops `h_k` | 1 | caught |
   | S3 Super `ofCert` drops `b_k` | 3 | caught |
   | S4 Super `ofCert` no coefficients | 4 | caught |
   | S5 Super `fullCert` none on `integral` | 4 | caught |
   | S6 Super `fullCert` some off `integral` | 2 | caught |

   Proofs-on (caught by compile errors, the draft's proofs and the body pins): Q1 X9 leaves the
   remainder as an integrand; Q2 X9 drops the source equation; Q3 `G0XFull.val` drops `certVal`;
   Q4 its log sign; Q5 E7′ leaves `a₀` as an integrand; Q6 E7′ drops the no-generator conjunct;
   Q7 `SupFull.val` drops `certVal`; Q8 X9's `HoldsPre` drops the remainder: 8 of 8.

   **The first run (same spec) had two survivors, G5 and S2**: no test input had `c₀ ≠ 0` (no
   corpus `integral` does: probed over the 16 entries) or a Hermite part `h_k ≠ 0` (none of the
   Super test certificates). Two constructed controls were added: `D(√u) + u′/u` (`c₀ = −2`) and
   `D(y/x) + x` on `y³ = x² + 1` (`h₁ = 1/x`, `a₀ = x`; certificate from
   `scripts/sup_frontend.py`, accepted by `rischSup`'s checks). The run above is with them.
9. **Corpus reach.** Measured through the Lean entry points (the table above).
10. **Non-vacuity.** As the failure-site row: unchanged.
11. **Routing conservativity.** No routing change. `Routed4.Holds` passes `C`; `Test/Route4Checks.lean`
    and `Test/Route4R2Checks.lean` compile unchanged (verdicts and routes).
12. **Negative controls are non-vacuous.** Each of `test_adr11B_statements.py`'s 23 controls fails
    at the line it perturbs (scratch check `~/scratch/g0x-super/gen/fail_sites.py`); the pre-
    amendment-body perturbations (X9, E7′) are equal to the amended ones under `hconst` (S-G3,
    S-S3), so only the body pins catch them, which is what they test.
13. **Implementations of a level's questions.** Not applicable (no level questions).
14. **Statement check in `ci.yml`.** At build, with the `fullsuite.sh` step, in the same merge.

## Tests

- `Test/Adr11B.lean`: 35 `#guard`s (the table above, the constructed `c₀` and Hermite-part controls, `chainPart`: the complete certificate's `v`,
  `c₀`, `w` are the answer's; `checkTowerIntegral` on `R_exp_1295`'s), and two proved tests
  (F1′ for the amended X9; S-G0's computation on `Dη 1 1 2`). Narrow imports
  (`Risch.NLM.EvenPart`, `Risch.Super.EvenPart`): about 8 s, 3.4 GB.
- `Test/Adr11BStatements.lean`: 9 statement copies (`type_of%`, `#same_binders`), body pins of
  both amended meanings (every clause), both `HoldsPre`s, every `fullCert` per constructor, both
  `val`s, `ofCert`, and the types of X9, E7′ and their `HoldsPre`s. 2.8 s.
- `scripts/test_adr11B_statements.py`: 2 positive, 23 negative controls, pass.
- Recompiled, unchanged: `Test/Adr31RStatements.lean`, `Test/Route4Checks.lean`,
  `Test/Route4R2Checks.lean`, `Test/SupChecks.lean`, `Test/SupPath.lean`,
  `Test/SupSignedOff.lean`, `Test/SupSwapModel.lean`. Changed (above): `Test/Adr28Statements.lean`,
  `Test/Adr28RStatements.lean`, `Test/NLMChecks.lean`; all compile.

## Build plan (after sign-off and review)

- **B-b1:** rebase onto `main` once amendment A has landed (the branch is built on it).
- **B-b2:** lemma-map rows `RISCH-0011-7` onward; `fullsuite.sh` and `ci.yml` lines for
  `test_adr11B_statements.py` (item 14), with the four CI self-tests; pointer lines in ADRs 0028
  and 0019; README's G0X and Super paragraphs (amendment A's L-3 text: "still left as an
  integrand") updated.
- **B-b3:** the full `Test/` run; `run_route5_corpus.py` in full (the merge touches `Risch/Route/`);
  the gate.
- **Stop triggers.** B-S1: a citation of X9 or E7′ that does not have `CharZero C` in context
  (none found: `lake build Risch` is green). B-S2: any verdict change (none: the runs are untouched).

## Commands run (2026-11-20)

- `lake build Risch`: exit 0 (4814 jobs).
- `lake env lean` on `Test/Adr11B.lean`, `Test/Adr11BStatements.lean`, `Test/Adr28Statements.lean`,
  `Test/Adr28RStatements.lean`, `Test/Adr31RStatements.lean`, `Test/NLMChecks.lean`,
  `Test/Route4Checks.lean`, `Test/Route4R2Checks.lean`, `Test/SupChecks.lean`, `Test/SupPath.lean`,
  `Test/SupSignedOff.lean`, `Test/SupSwapModel.lean`: all exit 0.
- `python3 scripts/test_adr11B_statements.py`: passed (2 positive, 23 negative controls).
- `python3 scripts/test_adr28_statements.py`: passed (2 positive, 35 negative controls).
- `python3 scripts/test_adr28R_statements.py`: passed (3 positive, 24 negative controls).
- `python3 scripts/check_failure_sites.py notes/decisions/0011-amendment-B-g0x-super.md --section
  "Pre-sign-off checklist (CLAUDE.md)" --draft <concatenation of Risch/NLM/EvenPart.lean,
  Risch/Super/EvenPart.lean, Risch/NLM/SoundNE.lean, Risch/Super/Sound.lean>`: exit 0,
  "failure-site check passed (9 rows …)".
