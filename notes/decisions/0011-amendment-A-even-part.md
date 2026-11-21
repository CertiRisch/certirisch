# ADR 0011 amendment A: the Hyp-family routes integrate the even part `A` (a complete antiderivative certificate)

- **Status:** **signed off by the lead, 2026-11-20** (draft v2 at `35788fa1`, after the targeted re-review `notes/reviews/2026-11-20-adr11Av2.md`: ready for sign-off, three Low findings and two nits, folded in below under "Sign-off"). **Built** on branch `adr11A-build` (see "Build"; A-S1 fired and was decided by the lead); trust base awaiting sign-off; not merged.
  - The lead answered decisions 1–5 (2026-11-19, below).
  - v1 (`24a6016f`) was reviewed: `notes/reviews/2026-11-20-adr11A.md` (two Medium, four Low, four nits).
  - v2 resolves every finding as the lead's brief directs ("Draft v2" below), and folds in the route-family audit ("The route-family audit").
- **Amends:** the meanings of the Hyp family's `integral` answers:
  - ADR 0011's E7 (`HypResult.Holds`, as amended by F3);
  - ADR 0013's F5 (`HypBResult.Holds`);
  - ADR 0015's L5 (`HypKResult.Holds`).

  The routed readings that quantify over them change with them (ADR 0014's F6 `hypReads`, ADR 0017's E7–E8 `hypBReads`/`hypKReads`, ADR 0024's Q6), but not textually: they cite `.Holds`. The record lives under ADR 0011, the origin of the even/odd split `A + B·y` and of the meaning the others inherit, by the letter convention (no ADR number needed).
- **Branch:** `hyp-even-part` (worktree `~/scratch/wt-hyp-even`, from `origin/main` `e41e9424`).
  - Scratch: `~/scratch/adr11A/` (`lean/DraftHypA.lean`, `lean/TestsHypA.lean`, `mutants.json`, logs).
  - Copies are in `notes/research/hyp-even-part/`.
- **Draft environment:** compiled in the worktree against `main` (`e41e9424`). `.lake/build` was copied from `~/scratch/wt-drift` (`298376ed`), which differs from `e41e9424` under `Risch/` only by 21 added `Risch/G5/` files, none imported here.
- **From:** the A7 scoping session (`~/scratch/a7-scope/REPORT.md`, C2 and its addendum) and the lead's brief below.

## Brief (the lead, 2026-11-19, verbatim)

> Good work: this is a real gap. Draft an amendment to the Hyp-family
> route ADRs (the plain and normalized Hyp, HypB, HypK routes): the
> routes integrate the y-free part A with risch Tower.base A (always
> integral) and include its certificate, so an integral answer's
> certificate is a complete antiderivative of the whole integrand.
> State: the amended meaning (srcVal = (∫A + odd-part antiderivative)′,
> no ev A left as integrand); conservativity (verdicts unchanged; the
> 78 trig entries' certificates unchanged since A = 0); e1, e2 as tests
> with A ≠ 0 and e0 as control; whether the analytic layer (ADR 0040's
> transfer, A5a) needs any change. Name the signed-off statements it
> touches. Full checklist (--strict-listings); stop for my review
> brief.

## The lead's answers to decisions 1–5 (2026-11-19, verbatim)

> Answers: (1) accepted: the full certificate as a function of the
> answer, run untouched; (2) replace the three Holds bodies keeping the
> names; (3) keep W5, add the amended form beside it; (4)
> notElementaryLog unchanged; (5) yes: a short read-only audit of every
> other route family (Jac, Super, GCInt, G0X, G0F, Sub, G0K, Sq, and
> any others) for an integral answer whose certificate leaves part of
> the integrand unintegrated; report findings before the build. The
> review is starting.

## Sign-off (the lead, 2026-11-20)

The lead's message, verbatim:

> ADR 0011 amendment A v2 re-review: copy
> ~/scratch/review-adr11Av2/REPORT.md verbatim into notes/reviews/ with
> the provenance check. Signed off. Fold in: L-1 (at the build, keep
> Risch.G0F.risch_base_integral's full name or update lemma-map row
> RISCH-180 in the same merge); L-3 (the README's G0X and Super
> paragraphs say the remainder is still left as an integrand); the two
> nits. Record the sign-off, merge the amendment (docs-only, under the
> lock), and build it under A-S2 and its triggers. Then draft the
> G0X/Super follow-up: propose the fix for G0X's missing constant field
> C (L-2: add C, state at Routed4, or a C-free value) for my decision;
> measure certificate changes in every test file reaching a G0X answer
> (Route4*, G0FRouteChecks, Adr28*, NLMChecks).

**What is signed off:** draft v2 as committed at `35788fa1`: D-E1–D-E3, D-E3′, the three replaced `Holds` bodies (E7, F5, L5), S-E1–S-E7, the tests (Appendix B) and the build plan, with the re-review's findings folded in as follows (no Lean text changed):

| finding | folded in |
|---|---|
| L-1 | A-b2 keeps the moved lemma's full name `Risch.G0F.risch_base_integral` (its new module reopens `namespace Risch.G0F` for it), so lemma-map row RISCH-180 stays valid. If the name cannot be kept, RISCH-180 is updated in the same merge (pre-flight runs `check_lemma_map.py --text-only`). RISCH-180 and ADR 0031 F4's citation of `hasLF_psiX` are on the touched list (bookkeeping). |
| L-2 | For the follow-up (below, "Follow-up: G0X and Super"). The audit's "S-E2 applies unchanged" for G0X is withdrawn: G0X's meaning has no constant field `C`. |
| L-3 | README: the G0X and Super paragraphs say the identity leaves the rational remainder (`w`, `a[0]`) as an integrand, pending the follow-up. |
| N-1 | The S-E7c row says what the four delegating lemmas state. |
| N-2 | The appendix headings name the committed copies in `notes/research/hyp-even-part/lean/`. |

## Build (branch `adr11A-build`, from `main` `b05626d3`; 2026-11-20)

**Stop trigger A-S1 fired at A-b1, and the lead decided it (2026-11-20).** The amended bodies use
`certVal C`, which needs `[CharZero C]`; the pre-amendment bodies used no instance on `C`. So
E7, F5 and L5 (and through them T7, J12, K11) take `[CharZero C]`, and the routed readings that
declared `C` with `[Field C] [Algebra C L]` only no longer elaborated. The lead's decision,
verbatim:

> Option 1, signed off: add [CharZero C] to hypReads (ADR 0014 F6) and
> hypBReads/hypKReads (ADR 0017 E7–E8), recorded in the ADR as a
> signature change required by certVal (the meaning changes only for
> constant fields of characteristic p, which no realization uses).
> Confirmed: HoldsOdd keeping the old bodies verbatim with S-E3 as
> Holds ↔ HoldsOdd; S-E4, S-E3′, S-E6 not restated (record why). Then
> A-b3–A-b5, the full Test/ run, run_route5_corpus.py, and stop for
> trust-base sign-off (the new statement check and script, the
> fullsuite/ci.yml lines) before the gate. Then the G0X/Super draft,
> with the CharZero constraint in its options for C.

- **The signature change** (signed off): `hypReads` (ADR 0014 F6, `Risch/Route/Run.lean`),
  `hypBReads` and `hypKReads` (ADR 0017 E7–E8, `Risch/Route/Run2.lean`) take `[CharZero C]`. It is
  required by `certVal`. Every caller already has the instance (`Routed.Holds`, `Routed2.Holds`,
  `Routed3.Holds` and the soundness theorems' contexts), and `sqReads` already took it. The
  meaning changes only for a constant field of characteristic `p`, which no realization uses. The
  draft's `hypReadsA` etc. had the instance from the draft's `variable` line, so neither review
  saw it. `Test/Adr11AStatements.lean` compares copies of the three readings with the library's by
  `rfl`, and its negative-control script checks that the pre-build signature no longer elaborates.
- **`HoldsOdd`** (confirmed): `HypResult.HoldsOdd`, `HypBResult.HoldsOdd`, `HypKResult.HoldsOdd`
  keep the pre-amendment bodies verbatim (pinned by `Test/Adr11AStatements.lean`). S-E3 is stated
  as `Holds ↔ HoldsOdd` (`Risch.Hyp.EvenPart.{HypResult,HypBResult,HypKResult}.holds_iff_holdsOdd`).
  H8, G3 and M4 keep their statements; each is proved from a `…_soundOdd` theorem (the old proof,
  stated with `HoldsOdd`) and S-E3.
- **Not restated (confirmed), and why.** The draft's S-E4 (`rischHyp_soundA` etc.: the entry
  points satisfy `HoldsA`), S-E3′ (`TorResult.holdsA_iff` etc.: `HoldsA ↔ Holds` for T7, J12, K11)
  and S-E6 (`hypReads_iff` etc.: the readings with `HoldsA` ↔ the signed-off ones) relate the
  draft-only definitions `HoldsA`, `…ReadsA` to the signed-off ones. Decision 2 replaces the
  `Holds` bodies keeping the names, so at build those definitions *are* the signed-off ones, and
  each of the three statements becomes `P ↔ P` (or H8/G3/M4 themselves). Their content, the
  amended meaning against the old one, is S-E3's.
- **Where things are.** D-E1 `baseInt`, `HypFull`, `HypFull.val`, `HypResult.fullCert`, E7's body:
  `Risch/Hyp/Defs.lean`. `HypBFull`, `HypBFull.val`, `HypBResult.fullCert`, F5's body:
  `Risch/Hyp/LogCert.lean`. `HypKFull`, `toK`, `HypKFull.val`, `HypKResult.fullCert`, L5's body:
  `Risch/HypK/LogCert.lean`. S-E1, S-E2, S-E3/S-E7b/S-E7c (Hyp): `Risch/Hyp/EvenPart.lean`; HypB's:
  `Risch/Hyp/EvenPartB.lean`; HypK's and S-E7a: `Risch/HypK/EvenPart.lean`; Tor/Jac/JacK's
  `fullCert`, their S-E7b/S-E7c, S-E7d, S-E5: `Risch/Route/EvenPart.lean`. A-b2:
  `Risch/NLM/PsiX.lean` (the `PsiX` section and `Risch.G0F.risch_base_integral`, verbatim, full
  names kept; lemma-map RISCH-180 unchanged).
- **A-b3.** Proof patches: K4a (`Route/Equations.lean`) and W5 (`Route/Norm.lean`) use
  `rischHyp_soundOdd`. `Test/HypLogGenControl.lean`'s `integralLog` example and lemmas state the
  amended clause (Appendix B's restatements, under the file's names); `notElementaryLog` unchanged.
  Tor's, Jac's and JacK's soundness needed no change.
- **A-b4.** `Test/Adr11A.lean`: Appendix B (73 `#guard`s, the review's probe, the proved value
  tests), narrow import `Risch.Route.EvenPart`; 12.9 s, 3.75 GB (A-S4 not reached).
- **A-b5.** `Test/Adr11AStatements.lean` and `scripts/test_adr11A_statements.py` (2 positive, 19
  negative controls; each fails at its intended line); lemma-map RISCH-0011-1 to -6; the
  `fullsuite.sh` and `ci.yml` lines (item 14). **Trust base signed off by the lead (2026-11-20),
  verbatim:**

  > Signed off: Test/Adr11AStatements.lean, scripts/
  > test_adr11A_statements.py, and its fullsuite.sh and ci.yml lines.
  > Route5: quote both lines in the merge message (the full run's 48 of
  > 71, and the solo re-run of G0F-1376/1377/1392 answering in
  > 1082–1095 s, noting the load). Run preflight and gate_merge.sh
  > adr11A-build.
- **The mutation spec, re-targeted at the library** (harness rule 10): `notes/decisions/0011A-mutants.json`.
  - Its draft is the 147 modules from `Risch.Hyp.Defs` to `Risch.Route.EvenPart`, in dependency order; its test file is `Test/Adr11A.lean`.
  - The patterns were adapted to the library's text (`EvenPart.`-qualified names, `ofQ`).
  - P10 now mutates HypK's `.base` clause to read `HoldsOdd`: the draft's form became a no-op once `HoldsA` was renamed `Holds`.
  - P11 mutates T7 itself (`Risch/Tor/Defs.lean`), since the draft's copy D-E3′ no longer exists.
  - `python3 scripts/mutate_common.py notes/decisions/0011A-mutants.json --root . --strict-listings`: exit 0. BASE 61.6 s (1,429 proofs `sorry`'d, rule 12); 23 caught and 1 equivalent (M2), identical mutant for mutant to the signed-off table. Proofs-on: BASE 130.0 s, 12 of 12 caught.
  - Output: `notes/research/hyp-even-part/mutation-run-library.txt`.
- **The full `Test/` run** (`python3 scripts/run_tests.py --jobs 6`, at `81ef04ae`): `tests fail=0`,
  exit 0. Parallel: 378 files, 1,436 s; timed: 15 files, 1,128 s; max peak RSS 14,674 MB.
  `Test/Adr11A.lean` 9.9 s, 4,464 MB; `Test/Adr11AStatements.lean` 2.8 s, 4,450 MB;
  `Test/HypLogGenControl.lean` 2.9 s, 5,194 MB.
- **`run_route5_corpus.py`** (in full, `nice -n 19`, 1200 s per entry, no lock, at `81ef04ae`):
  `route5: 48 g0f integral of 71; {'g0f integral': 48, 'base report rootOverLog': 2, 'over 1200 s': 21}`,
  exit 0, against the recorded 51. The three missing entries, G0F-1376, -1377 and -1392 (recorded
  1058–1198 s), hit the 1200 s limit while the machine was also running this build's mutation
  harness and G0X scans. Re-run alone (`--only 1376,1377,1392`, load average about 15 from other
  workloads): all three `ok … g0f integral`, in 1094.8, 1084.1 and 1082.2 s. That run's final
  `routecheck --prefix R5:` step exited 2 only because all three exceed the 600 s routecheck
  threshold, so its R5 list was empty; the verdict comparison before it passed. Neither run's
  regenerated files are committed (`--only` records nothing; the loaded full run's outputs are kept
  at `~/scratch/adr11A/route5_results.loaded.json`).

## Follow-up: G0X and Super (the lead, 2026-11-20)

**Done** as ADR 0028 amendment F (G0X; option (a): X9 takes `C` with `[CharZero C]`) and ADR 0019
amendment F (Super), both signed off 2026-11-20 (`0028-amendment-F-full-certificate.md`,
`0019-amendment-F-full-certificate.md`). L-2's `C` question was decided as option (a); the
review of the follow-up found S-E2's `hconst` unnecessary for `certVal` (its M-1:
`certVal_baseInt_charZero`), which this amendment's S-E2 keeps (every use passes a realization's
`const`).

The lead's decision, verbatim: "Agreed: extend the fix to G0X and Super as a follow-up amendment after A lands, using A's pattern (full certificate as a function of the answer, meanings proved equivalent, conservativity checked), with R_exp_1295 (w = 3/x) as its motivating corpus case."

The re-review's L-2 adds a design choice for G0X, which goes to the lead with the follow-up's draft: G0X's meaning (ADR 0028's X9, `G0XResult.Holds`) is stated over `L` alone, with no `C`, while `certVal`'s root sums need one. The options are to add `C` to X9, to state the complete identity at `Routed4`'s level, or to use a `C`-free value. Super's realization carries `C`, so A's pattern applies there as is. The follow-up measures certificate changes in every `Test/` file that reaches a G0X answer (the `Route4*` files, `G0FRouteChecks`, the `Adr28*` statement checks, `NLMChecks`).

## Draft v2 (the review of `24a6016f`)

| finding | resolution in v2 |
|---|---|
| M-1(a) | `HypKResult.fullCert` delegates on `.base r` to HypB's certificate, read over `K(x)` by `HypBFull.toK` (`ofQ` on `w`, `a`, `b`; the rational coefficients cast into `K`). Its value is kept: `HypBFull.val_toK` (S-E7a). The docstring is corrected (N-2). |
| M-1(b) | `fullCert` for Tor (`TorResult.fullCert`), Jac (`JacResult.fullCert`) and JacK (`KResult.fullCert`), each delegating (`.base` / `.jac`), `none` otherwise. |
| M-1(c) | Proved lemmas for all six families: `fullCert = some f → srcVal = val R f` wherever the amended meaning holds (S-E7b ×6); `fullCert.isSome` iff the answer is `integral`-kind (S-E7c ×6); the entry-point corollaries for any producers (S-E7d: `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`, `rischTor_fullCert`, `rischJac_fullCert`, `rischK_fullCert`). v1's S-E4′ (`rischHyp_fullCert`, an existential form) is replaced by S-E7d's. |
| M-1(d) | The reviewer's probe (P1–P5) is kept in the tests (namespace `ReviewProbe`). **One changed expectation:** P1's `fullCert.isSome == some false` asserted the defect and is now `some true`. Extended with the base shape `x²/2` and `w = ofQ 1` on HypK's `.base (.stage2a …)` path; Tor, Jac and JacK's complete certificates on it; HypK's `.base (.integralLog …)` path (coefficient `1/3 ∈ K`, `a`, `b` by `ofQ`); and P3's control extended (`fullCert` none on HypK's refusal). |
| M-2 | `fullCert` is `none` on: Hyp's `notElementary` (with `A = x`); a refusal; HypB through stage 2a's `notElementary`; HypB's `notElementaryLog` (the ADR 0013 example, with `A = 0` and `A = x`); HypK's refusal. Stage 2a with `h = 0`, `b = 1` checks `w = h + b = 1` (X3). The normalized HypB through stage 2a is tested. Proved value tests `val_b` (HypB) and `val_k` (HypK). X1–X3 are in the spec and caught (item 8). |
| L-1 | Tor's T7, Jac's J12 and JacK's K11, and their soundness theorems (`rischTor_sound`, V11 `rischJac_sound`, `rischK_sound`), are in the touched list. Their amended meanings are written out in the draft (`TorResult.HoldsA`, `JacResult.HoldsA`, `KResult.HoldsA`, D-E3′), each proved equivalent to the signed-off one (S-E3′). `Test/HypLogGenControl.lean`: the two `integralLog` lemmas (and the `Iff.rfl` example) are restated with the amended clause in the draft tests (`old_integralLog_holdsA`, `new_integralLog_falseA`), to replace the old ones at build; `new_notElementaryLog_false` is unchanged (decision 4). They cannot cite `Holds`: the mutated input has no proof of the real check, which the `integralLog` constructor needs. So they are updated at build, as the brief allows. |
| L-2 | The three amended bodies are pinned by `Iff.rfl` in the draft tests (unfolded: `certVal C R.ev (baseInt inp.A) + …`). `Test/Adr11AStatements.lean` carries these pins at build, and its negative-control script mutates a body (drops `certVal`) and shows the pin fails (item 14, A-b5). |
| L-3 | **A-S2 resolved in scratch.** `NLM/Sound.lean`'s `PsiX` section (`X_transcendental`, `psiX`, `psiX_algebraMap`, `psiX_X`, `psiX_C`, `psiX_deriv`, `hasLF_psiX`, `eq_psiX_iota`) and `risch_base_integral`'s proof, verbatim, compile in a file importing only `Risch.Hyp.Split`, `Risch.Hyp.Field` and `Risch.Tower.Uniqueness`, all below `Hyp.Sound` (Appendix C; 2.30 s, standard axioms). None of these names is in ADR 0028's text (`grep`), so they are untrusted helpers, not signed-off declarations. The build moves the section into a new module below `Hyp.Sound` (namespace kept, `NLM/Sound.lean` imports it). A-S2 stays as a stop trigger. |
| L-4 | README line 71 now cites `routeExpr_sound` (through `Routed.Holds`) for the certificate's identity and `routeExpr_integral` for the elementary integral, and says the Hyp identity covers the odd part only, pending this amendment. Docs only, in this branch. |
| N-1 | Counts are corrected: v1 had 38 `#guard`s; v2 has 73. |
| N-2 | `HypKResult.fullCert`'s docstring matches its code (M-1(a)). |
| N-3 | Path coverage: HypK's `.base` is "unreachable on the routers; reachable from `rischHypK`, `rischTor`, `rischJac`, `rischK` with stage-2a or ℚ-log producers", and now tested there. |
| N-4 | Rule 9c table: one sentence on why `A` (and so `baseInt A`) is canonical. |

**Statement changes in v2, complete.**
- **Replaced:** S-E4′ `rischHyp_fullCert` (v1: `(∃ integral) → ∃ f, fullCert = some f ∧ srcVal = val`) is now S-E7d's `fullCert = some f → srcVal = val`, with S-E7c giving `isSome` on exactly the `integral`-kind answers.
- **Changed definition:** `HypKResult.fullCert`'s `.base` case (`none` in v1).
- **New:** `HypBFull.toK`, `TorResult.fullCert`, `JacResult.fullCert`, `KResult.fullCert` (D-E2); `TorResult.HoldsA`, `JacResult.HoldsA`, `KResult.HoldsA` (D-E3′); S-E3′ ×3; S-E7a–S-E7d.
- **Unchanged:** every other v1 definition and statement.

## Summary

**The gap.** Hyp's input is `y² = P` with the source written `A + B·y` (`toH`, checked by `checkSrcH`).
- Each `integral` meaning today reads `srcVal = ev A + (odd part's antiderivative)′`:
  - Hyp: `((h + b)·y)′`;
  - HypB: `(w y)′ + Σ c((log u)′ − (log σu)′)`;
  - HypK: the same over `ℚ(√d)`.
- The even part `A ∈ ℚ(x)` stays an integrand. Its elementary integral exists only through H4 (`hasElementaryIntegral_odd_iff`, non-constructive).
- No check reads `A` (`checkCurve`, `crOf`, `checkInf`, `checkLin`, `checkLog`, `checkLogK` read `P`, `B` and the witness).
- The A7 scoping found `A ≠ 0` answers on both the plain and the normalized route. They are this amendment's tests `e1` and `e2`.
- README's ADR 0014 paragraph says "a routed `integral` states its antiderivative in every model". For the Hyp family that is true today only of the odd part.

**The amendment.**
1. **D-E1 `baseInt A`.** The even part's certificate: v1's `risch` on the base tower `ℚ(x)`, which always answers `integral` (S-E1 `baseInt_check`, from `G0F.risch_base_integral`).
   - It is canonical: a function of `A`, which is problem data computed from `e` (`toXY`, `toH`; rule 9c).
   - No producer supplies it.
2. **D-E2, the answer's complete certificate** `fullCert`, and its value `val`:
   - Hyp: `⟨baseInt A, h + b⟩`, the antiderivative `∫A + (h + b)·y`.
   - HypB: `⟨baseInt A, w, logs⟩` (HypB's stage-2a `integral` as `⟨baseInt A, h + b, []⟩`), the antiderivative `∫A + w·y + Σ c(log u − log σu)`.
   - HypK: the same over `ℚ(√d)`; on `.base r` (HypB's answer), HypB's, read over `K(x)` (`HypBFull.toK`; v2, M-1).
   - Tor, Jac and JacK (ADRs 0020, 0023, 0027), whose `integral` answers are HypK's: HypK's (v2, M-1).
3. **D-E3, the amended meanings `HoldsA`.** At build these become the bodies of the three signed-off `Holds`; the names are kept. `integral`: `srcVal = val R (complete certificate)`, i.e. `srcVal = (∫A + odd part's antiderivative)′`, **with no `ev A` left as an integrand.** The other cases are unchanged (decision 4 covers `notElementaryLog`).
4. **The meaning is equivalent to the signed-off one in every realization** (S-E3 `holdsA_iff` ×3), because `(∫A)′ = A` there (S-E2 `certVal_baseInt`). So:
   - the entry points' soundness carries over (S-E4);
   - so does W5 on the original curve (S-E5);
   - the routed readings are unchanged up to `↔` (S-E6), and so are Tor's, Jac's and JacK's meanings (S-E3′, v2).
   - On every family, the complete certificate's value is the source wherever the meaning holds, and it is `some` exactly on the `integral`-kind answers (S-E7, v2).
   - **No verdict and no answer changes**, and the run is not touched (decision 1).
5. **Tests.** `e1`, `e2` (Hyp, plain and normalized), HypB (plain, normalized, and through stage 2a) and HypK (plain, normalized), each with `A = x`, and the controls with `A = 0`:
   - `e0`;
   - the corpus entries `hypB … m:702` and `hypK … m:746`.

   The `A ≠ 0` answers' complete certificates carry `∫x = x²/2`, and the controls' carry the empty certificate.

| part | content | in the draft |
|---|---|---|
| D-E1 | `baseInt` | definition |
| D-E2 | `HypFull`, `HypBFull`, `HypKFull`; `HypBFull.toK` (v2); `HypResult.fullCert`, `HypBResult.fullCert`, `HypKResult.fullCert`, `TorResult.fullCert`, `JacResult.fullCert`, `KResult.fullCert` (the last three v2); `HypFull.val`, `HypBFull.val`, `HypKFull.val` | definitions |
| D-E3 | `HypResult.HoldsA`, `HypBResult.HoldsA`, `HypKResult.HoldsA` | definitions |
| D-E3′ (v2) | `TorResult.HoldsA`, `JacResult.HoldsA`, `KResult.HoldsA` (the draft's statement of what the three signed-off meanings become through `.base`/`.jac`) | definitions |
| S-E1 | `baseInt_check` | **proved** |
| S-E2 | `certVal_baseInt` | **proved** |
| S-E3 | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` | **proved** |
| S-E3′ (v2) | `TorResult.holdsA_iff`, `JacResult.holdsA_iff`, `KResult.holdsA_iff` | **proved** |
| S-E4 | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA` | **proved** |
| S-E5 | `rischHyp_norm_origA` | **proved** |
| S-E6 | `hypReadsA`, `hypBReadsA`, `hypKReadsA` (definitions); `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` | **proved** |
| S-E7 (v2) | `HypBFull.val_toK` (a); `HypResult/HypBResult/HypKResult/TorResult/JacResult/KResult.fullCert_val` (b); `….fullCert_isSome_iff` ×6 (c); `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`, `rischTor_fullCert`, `rischJac_fullCert`, `rischK_fullCert` (d) | **proved** |
| tests | 73 `#guard`s (v1: 38); `val_e1`, `certVal_zero_ne`, `val_b`, `val_k`, `old_integralLog_holdsA`, `new_integralLog_falseA`; three `Iff.rfl` pins of the amended bodies | pass; **proved** |

- **No `sorry`:** `grep -c sorry` on the combined file gives 0.
- **Axioms:** all 31 `#print axioms` lines (draft statements and test lemmas) show `[propext, Classical.choice, Quot.sound]`.

## Decisions for the lead (answered 2026-11-19: (1)–(4) as recommended, (5) audited; see above)

1. **How the answer "includes" the certificate.**
   - **(a) Recommended: a projection of the answer.** `fullCert` is computed from the answer and `A` (`baseInt inp.A`). The run (`rischHyp`, `rischHypB`, `rischHypK`, `routeExpr*`, `routeTrig*`) is not changed, so verdicts and answers are unchanged by construction. Rule 9c holds: the base certificate is the output of a verified deterministic procedure on problem data, so it is canonical, and nothing is supplied.
     - **Where this differs from the brief's wording:** the run does not itself call `risch Tower.base A`. The integration happens in `fullCert`, which is part of the answer's certificate as a definition, not as stored data.
   - **(b) A constructor field, filled by the run.** Each `integral` constructor of `HypResult`, `HypBResult` and `HypKResult` would gain `ia : TowerIntegralCert Tower.base inp.A`, plus a proof that it equals `baseInt inp.A` or passes `checkTowerIntegral`.
     - This changes three signed-off inductive types (ADR 0011 E5, ADR 0013 F4, ADR 0015 L3) and every positional pattern on them. `grep` finds about 50 positional `.integral`/`.integralLog`/`.integralLogK` patterns across `Risch/` and `Test/`.
     - It adds no meaning that (a) lacks.
     - Estimate: +300–600 lines over (a), calibrated.
2. **The meanings' bodies.**
   - **Recommended, the brief's form:** at build, `HoldsA`'s bodies replace the three `Holds` bodies (names kept). The routed readings, which cite `.Holds`, then carry the amended meaning with no textual change.
   - The old form survives as a lemma (S-E3, read right to left).
   - Alternative: keep `Holds` and add `HoldsA` beside it. This needs no downstream patching, but `ev A` stays in the signed-off meaning, which the brief rules out.
3. **W5 (`rischHyp_norm_orig`, ADR 0024).** Its statement names `R.ev s.A`.
   - **Recommended:** keep it (it is a true signed-off statement about the realization) and add S-E5 beside it.
   - W5′ and W5″ conclude `.Holds R'`, so they carry the amended meaning automatically.
4. **`notElementaryLog` (HypB) is unchanged.** Its meaning keeps `ev inp.A` inside a decomposition that supports a `notElementary` claim. It names no antiderivative.
5. **Scope.**
   - Only the Hyp family (the brief).
   - A grep for the pattern `srcVal = … ev … .A +` in other `Holds` definitions finds it only in `Risch/Hyp/` and `Risch/HypK/`.
   - The other families' meanings (Jac, JacK, Super, Tor, GCInt, Sqrt, G5, NLM) were **not audited** for an analogous unintegrated part. Recommended: a short read-only audit before A7 scopes them.
   - *Answered (5): the audit is done; see "The route-family audit".*

## The route-family audit (2026-11-19, read-only; folded in at v2)

The full report and its probes are in `notes/research/hyp-even-part/audit/` (`REPORT.md`, `Probe.lean`, `G0XCorpus.lean`, `G0X1295.lean`, `SupCorpus.lean`). They were read at `e41e9424`, and every probe exited 0.

| family | `integral` certificate | finding |
|---|---|---|
| **G0X** (ADR 0028; routed by `routeExpr4`, `routeExpr5`'s `.base`) | `e = (ρ v)′ + c₀·logDeriv(ρ t) + ρ(↑w)`, `w ∈ ℚ(x)` the rational remainder | **gap: `w` is left as an integrand**. **In G0X's own corpus:** `R_exp_1295` answers `integral` with `w = 3/x`, through `routeExpr4` too. The other 9 corpus `integral` entries have `w = 0`; `x + R_exp_1226` reaches `w = x`. The meaning's first conjunct (`HasElementaryIntegral`) keeps it true. |
| **Super** (ADR 0019; not routed) | `srcVal = ev a[0] + (antideriv c)′` | **gap: the `y⁰` component `a[0]` is left as an integrand.** All 17 corpus `integral` entries have `a[0] = 0`. Rubi 1.3.2:1691 `+ x`, with the corpus certificate, reaches `a[0] = x`. |
| Tor (ADR 0020), Jac (ADR 0023), JacK (ADR 0027) | `integral` only through `.base`/`.jac`, HypK's | inherit the Hyp gap. **This amendment covers them** (v2: D-E2's `fullCert`, D-E3′, S-E3′, S-E7). |
| G0, Sub, G0K, G0F, Sq, GCInt, GCInt5, M2I, Const, B1 | the whole integrand (Sq integrates its rational component with its own `.rat` certificate, the shape this amendment adopts) | complete |
| v1 `risch`, ADR 0008's `integrateExpr`, ADR 0039's `RischResultK` | existential meanings over complete certificates | not this gap (A5a's subject) |

**Recommendation (for the lead; not in this amendment's scope):** give G0X and Super the same treatment, each in its own amendment or folded in here:
- `baseInt` on the remainder (`w`, `a[0]`);
- a complete certificate as a function of the answer;
- the leftover term replaced by `certVal C ev (baseInt ·)`. For Super, S-E2 applies unchanged. For G0X, `ρ ∘ up` is a ring hom out of `ℚ(x)` with `x ↦ X`, but **(re-review L-2) G0X's meaning has no constant field `C`**, which `certVal` and S-E2 need: a design choice for the follow-up (see "Follow-up: G0X and Super").

*Decided 2026-11-20: a follow-up amendment after this one lands (see "Follow-up: G0X and Super").*

G0X's measured certificate change is one corpus entry (`R_exp_1295` gains `3·log x`). No verdict changes.

## The amended meaning (D-E3), as it will read at build

```lean
def HypResult.Holds (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
      -- = certVal C R.ev (baseInt inp.A) + ((R.ev (c.h + c.lin.solVal)) * R.y)′
  | .notElementary .. => (unchanged)
  | .refused _ => True
```

HypB's `integralLog` and HypK's `integralLogK` read `srcVal = HypBFull.val R ⟨baseInt inp.A, c.w, c.logs⟩` and its HypK twin, where:
- `val = certVal C R.ev base + (w·y)′ + Σ c·(logDeriv(a + b y) − logDeriv(a − b y))`;
- `certVal` (ADR 0009's A1) is `(ev v)′ + Σ cᵢ logDeriv(ev uᵢ) + Σ_rs Σ_α α logDeriv(S(α))`: the derivative of the even part's antiderivative `v + Σ cᵢ log uᵢ + Σ α log S(α)`.

## Signed-off statements and definitions this touches

**Changed at build (definitions, sign-off needed):**
- ADR 0011's E7 `HypResult.Holds` (`integral` body);
- ADR 0013's F5 `HypBResult.Holds` (`stage2a` through E7; `integralLog` body);
- ADR 0015's L5 `HypKResult.Holds` (`integralLogK` body).

**New (sign-off needed):** D-E1–D-E3, D-E3′ and S-E1–S-E7 (S-E4′ replaced by S-E7d in v2).
- `baseInt` is a new definition that a headline statement's meaning will depend on, so it falls under CLAUDE.md's "any new definition that a headline statement depends on".

**Unchanged in text, changed in meaning through `.Holds` (each proved equivalent):**
- ADR 0014's F6 `hypReads` and `Routed.Holds`;
- ADR 0017's E7–E8 `hypBReads`, `hypKReads`, `Routed2.Holds`;
- ADR 0024's Q6 `Routed3.Holds`;
- ADR 0022/0024's trig readings, which cite `routeExpr2`/`routeExpr3`'s `.Holds`;
- (v2, review L-1) ADR 0020's T7 `TorResult.Holds`, ADR 0023's J12 `JacResult.Holds` and ADR 0027's K11 `KResult.Holds`. Their `integral` answers are HypK's (`.base`/`.jac` cite `.Holds`). S-E3′ proves each equivalent, with the draft's D-E3′ stating what they become.

**Signed-off soundness theorems whose meaning changes through `.Holds` (statements unchanged; v2, review L-1):** ADR 0020's `rischTor_sound` (`Risch/Tor/Run.lean:115`), ADR 0023's V11 `rischJac_sound` (`Risch/Jac/Sound.lean:57`) and ADR 0027's `rischK_sound` (`Risch/JacK/SoundK.lean:81`). Their proofs delegate to `rischHypK_sound` in the `.base` case, so no patch is expected; the build confirms it.

**Signed-off statements whose proofs need patching (statements unchanged).** Each proof that unfolds an `integral` body needs one rewrite by S-E2 (or S-E3):
- H8 `rischHyp_sound` and H8′ `rischHyp_hasElementaryIntegral` (`Risch/Hyp/Sound.lean`);
- G3 `rischHypB_sound` (`Risch/Hyp/LogSound.lean`);
- M4 `rischHypK_sound` (`Risch/HypK/Run.lean`);
- the routes' soundness and `integral` corollaries that destructure these (`Risch/Route/{Sound,Run2Sound,Run3,Norm,Equations,BridgeHypK}.lean`, `Risch/Trig/{Reads,Run3}.lean`, `Risch/Tor/Run.lean`).

These are the files that cite the three soundness theorems or W5. Their statements are unchanged.

**Signed-off statements that stay true and unchanged.** These are statements about checks and realizations, not meanings:
- G9 `checkLog_srcVal`, M2 `checkLogK_srcVal`, H4 `hasElementaryIntegral_odd_iff`;
- `Route/Equations.lean:93`;
- W5 `rischHyp_norm_orig` (decision 3);
- the statement checks that pin them (`Test/Adr14Statements.lean:106`, `Test/Adr24Statements.lean:141`, `Test/HypSignedOff.lean`, `Test/HypKSignedOff.lean`).

**A test that pins a body (v2, review L-1).** `Test/HypLogGenControl.lean` (ADR 0013 amendment F5-gen, permanent):
- lines 86–88 prove `HypBResult.Holds R (.integralLog …) ↔ (… R.ev inp.A + …)` by `Iff.rfl`;
- `old_integralLog_holds` and `new_integralLog_false` (lines 97–108) state the old `integralLog` clause explicitly.

At build, all three take the amended clause. Their restated forms are in the draft tests and compiled: the `Iff.rfl` pin, `old_integralLog_holdsA`, `new_integralLog_falseA`. They cannot cite `Holds` itself: the mutated input `Ig` has no proof of the real check, which `.integralLog` needs. `new_notElementaryLog_false` and the `notElementaryLog` example are unchanged (decision 4). The file's purpose, the generator-free control, is unchanged.

**Lemma-map bookkeeping (re-review L-1).** Row RISCH-180 (ADR 0031) names `Risch.G0F.risch_base_integral` (`proved`), and ADR 0031's F4 row cites `hasLF_psiX`. Neither is a signed-off statement (`Test/Adr31Statements.lean` pins neither), so A-S2 does not fire. A-b2 keeps both full names; otherwise RISCH-180 is updated in the same merge.

**README (v2, review L-4).** In this branch the ADR 0014 paragraph now cites `routeExpr_sound` (through `Routed.Holds`) for the certificate's identity and `routeExpr_integral` for the elementary integral. It says the Hyp identity covers the odd part only, pending this amendment. At build that clause becomes "the complete certificate (`fullCert`, S-E7d)". At sign-off (re-review L-3) the G0X and Super paragraphs also say their identities leave the rational remainder as an integrand, pending the follow-up.

## Conservativity

- **Verdicts unchanged.** The amendment changes no run: `rischHyp`, `rischHypB`, `rischHypK`, `rischTor`, `rischJac`, `rischK`, `routeExpr`, `routeExpr2`, `routeExpr3`, `routeTrig`, `routeTrig3` and every producer are as on `main`. `fullCert` is a function of the answer. The routed verdicts in the tests (`some true` on `e1`, `e2`, `b2`, `k2`) are the signed-off run's.
- **Meanings equivalent.** S-E3 and S-E6 hold in every realization, so no `integral` reading is weaker or stronger. No answer flips, and no expected answer changes (rule 14).
- **The 78 trig entries' certificates.**
  - Their stored `A` is `0` in all 78 (A7 scope addendum: the script `count_A.py` over `Test/RouteNorm0*.lean`, with a negative control; `checkSrcH` forces the stored `A` to be the source's even part).
  - `baseInt 0` is the empty certificate (`#guard shape (baseInt 0) == (0, 0, 0)`).
  - `fullCert` copies the odd part verbatim (`h + b`; `w`, `logs`).
  - So each entry's complete certificate is its old one plus an empty even part. The controls `e0`, `b0` (corpus `hypB … m:702`) and `k0` (corpus `hypK … m:746`) machine-check this on three answers (`(…, true, some (0, 0, 0))`).

## The analytic layer: no change needed

`grep -rln 'HypResult\|hypReads\|hypBReads\|hypKReads\|HypRealization' Risch/Analytic` finds nothing.
- **ADR 0040's transfer (A3)** and **ADR 0041 (A4)** transfer only `notElementary` verdicts (`TrigTransfer.routeTrig3_notElementary_germ`, `Branch.negRad_not_elementary`). The amendment leaves every `notElementary` meaning textually unchanged.
- **ADR 0042 (A5a)** reads `integrateExpr`'s answers only, which this amendment does not touch.
- **A7 (scoped, not drafted).** The amendment settles its decision A7-D1 in favour of (a):
  - the Hyp family's pointwise statements will read `fullCert`;
  - the even part is A5a's `antiGerm` with `φ = ratHom z₀` on `baseInt A`, which is a `TowerIntegralCert Tower.base A`, the type A5a's branch layer takes unchanged.
  - The A7 scope's estimate row "A7-D1 (a)" (100–180 calibrated) drops the certificate part and keeps the branch layer (about 60–120).

## Definitions for sign-off (Lean text: Appendix A)

| id | name | what |
|---|---|---|
| D-E1 | `baseInt A : TowerIntegralCert Tower.base A` | `match risch Tower.base A with \| .integral ic _ => ic \| _ => ⟨0, [], []⟩`; the fallback is unreachable (S-E1) |
| D-E2 | `HypFull inp`, `HypBFull inp`, `HypKFull K inp` | `⟨base, odd⟩`; `⟨base, w, logs⟩`; `⟨base, w : LvlK K 0, logs : List (LogTermK K)⟩` |
| D-E2 | `HypResult.fullCert`, `HypBResult.fullCert`, `HypKResult.fullCert` | `some` on the `integral`-kind answers (HypB: `stage2a (.integral …)` and `integralLog`; HypK: `integralLogK`, and `.base r` through `HypBFull.toK` (v2)), `none` otherwise |
| D-E2 (v2) | `HypBFull.toK` | `⟨f.base, ofQ f.w, f.logs.map fun l => ⟨(l.c : K), ofQ l.a, ofQ l.b⟩⟩` |
| D-E2 (v2) | `TorResult.fullCert`, `JacResult.fullCert`, `KResult.fullCert` | delegate on `.base` (Tor, Jac) / `.jac` (JacK), `none` otherwise |
| D-E2 | `HypFull.val`, `HypBFull.val`, `HypKFull.val` | `certVal C R.ev base + (ev odd · y)′` (and the log part, as `logVal`/`logValK`) |
| D-E3 | `HypResult.HoldsA`, `HypBResult.HoldsA`, `HypKResult.HoldsA` | the amended meanings (above) |
| D-E3′ (v2) | `TorResult.HoldsA`, `JacResult.HoldsA`, `KResult.HoldsA` | the signed-off T7, J12, K11 with `.base`/`.jac` reading the amended meaning (draft only: at build they are the signed-off ones, unchanged in text) |
| S-E6 | `hypReadsA`, `hypBReadsA`, `hypKReadsA` | the routed readings with `HoldsA` (draft only: at build they are `hypReads` etc. themselves) |

There is no new `instance`.

**Sanity tests** (Appendix B; checklist item 2):

| test | shows | fails if |
|---|---|---|
| `shape (baseInt X) == (X²/2, 0, 0)`, `shape (baseInt 1) == (X, 0, 0)` | honest polynomial even parts integrate | `baseInt` were empty or wrong (M1) |
| `shape (baseInt 0) == (0, 0, 0)` | the degenerate `A = 0` gives the empty certificate | the 78 entries' certificates would change |
| `baseInt X⁻¹` one log `(1, x)`; `baseInt (1/(x²+1))`, `baseInt (1/(x²−2))` one root sum each; each passes `checkTowerIntegral` | log and root-sum even parts | — |
| `checkTowerIntegral Tower.base X ⟨X², [], []⟩ == false`, `⟨0, [], []⟩` for `X` and `X⁻¹` `== false` | S-E1's check rejects near-miss certificates (rule 9) | the check were vacuous |
| route guards (below) | `A ≠ 0` answers carry `∫x = x²/2`; controls carry the empty one; the odd and log parts are kept | M3–M13 |
| `fullCert` is `none` on `notElementary` (Hyp, `A = x`), refusals, stage 2a's `notElementary`, `notElementaryLog` (`A = 0`, `A = x`), HypK's refusal (v2) | no complete certificate off the `integral`-kind answers | X1, X2 |
| stage 2a with `h = 0`, `b = 1`: `w = 1` (v2) | the stage-2a odd part keeps `b` | X3 |
| the review's probe, extended (v2): HypK `.base` (stage 2a and `integralLog`), Tor, Jac, JacK | the delegating certificates, their base shape, `w`, and the lifted log term | N1–N8 |
| `val_b`, `val_k` (proved, v2) | HypB/HypK values with an explicit log part (minus sign) and `∫A` | P7–P9, P12 |
| three `Iff.rfl` pins (v2) | the amended bodies literally (L-2) | P1–P5 |
| `val_e1` (proved) | the complete certificate's value for `A = x`, odd part `1`, is `ev x + y′`, i.e. `(x²/2 + y)′` | S-E2 were wrong |
| `certVal_zero_ne` (proved) | dropping the even part changes the meaning: the empty certificate's value is `0 ≠ ev x` | — |

## Statements for sign-off (Appendix A)

| id | name | statement (short) |
|---|---|---|
| S-E1 | `baseInt_check` | `checkTowerIntegral Tower.base A (baseInt A) = true` for every `A` |
| S-E2 | `certVal_baseInt` | `ev : Lvl 0 →+* L`, `(ev x)′ = 1`, `C` constant (`C` algebraically closed, char 0) → `certVal C ev (baseInt A) = ev A` |
| S-E3 | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` | `r.HoldsA R ↔ r.Holds R` for every answer and realization |
| S-E4 | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA` | the entry points' answers satisfy `HoldsA` in every realization, for any producers |
| S-E3′ (v2) | `TorResult.holdsA_iff`, `JacResult.holdsA_iff`, `KResult.holdsA_iff` | `r.HoldsA R ↔ r.Holds R` (Tor, Jac, JacK) |
| S-E7a (v2) | `HypBFull.val_toK` | `HypKFull.val R f.toK = HypBFull.val R.toHypRealization f` |
| S-E7b (v2) | `HypResult.fullCert_val`, `HypBResult.fullCert_val`, `HypKResult.fullCert_val`, `TorResult.fullCert_val`, `JacResult.fullCert_val`, `KResult.fullCert_val` | `r.HoldsA R → r.fullCert = some f → R.srcVal = val R f` |
| S-E7c (v2) | `….fullCert_isSome_iff` ×6 | Hyp, HypB: `fullCert.isSome` ↔ the answer is `integral`-kind. HypK, Tor, Jac, JacK (re-review N-1): on `.base`/`.jac`, `isSome` ↔ the inner answer's `fullCert.isSome`, and `isSome` on HypK's `integralLogK`; with HypB's S-E7c this gives the closed `integral`-kind form, which is not stated separately |
| S-E7d (v2; replaces v1's S-E4′) | `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`, `rischTor_fullCert`, `rischJac_fullCert`, `rischK_fullCert` | for any producers, in every realization: `fullCert = some f → R.srcVal = val R f` |
| S-E5 | `rischHyp_norm_origA` | W5 with `certVal C R.ev (baseInt s.A)` in place of `R.ev s.A` |
| S-E6 | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` | the routed readings with `HoldsA` ↔ the signed-off ones |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage or check | input | witness or problem data |
|---|---|---|
| `baseInt` | `A` | problem data: the stored `A`, checked by `checkSrcH` to be `toH`'s even part of the source computed by `toXY`/`normXY` from `e` |
| `baseInt` | its certificate | **neither**: computed by `risch` (a verified deterministic procedure) from `A`; nothing is supplied, so the certificate is canonical |
| `fullCert` | the answer, `A` | the answer's witnesses (`HypCert`, `HypLogCert`, `HypLogCertK`, unchanged) and `baseInt A` |
| `HoldsA` | a realization `R` | quantified over all (unchanged) |

- No problem data is supplied by a producer.
- (v2, N-4) **`A` is canonical, so `baseInt A` is.** The stored `A` arrives in the producer's `HypStored`, but `checkSrcH` pins it with `decide` on `Lvl 0`, i.e. semantic equality in the field `ℚ(x)`, to `toH`'s even part of the source computed from `e`. Any accepted stored `A` is that element, and `baseInt` is a function of it.
- No completeness, totality or `unknown`-iff claim is made or changed.
- At build, a one-line generalization of S-E2 to **any** certificate passing `checkTowerIntegral Tower.base A` (from `checkTowerIntegral_sound_gen`) states rule 9c's "any witness that passes its checks" form, should a producer ever supply one.

### 2. Degenerate settings

| setting | result | backed by |
|---|---|---|
| `A = 0` | the empty certificate; the complete certificate is the old one | `#guard shape (baseInt 0) == (0, 0, 0)`; the controls `e0`, `b0`, `k0` |
| `A` constant (`1`) | `∫1 = x` | `#guard shape (baseInt 1) == (X, 0, 0)` |
| `A` with a log or a root-sum part (`1/x`, `1/(x²+1)`, `1/(x²−2)`) | log term, root sum | `#guard`s, each with `checkTowerIntegral` |
| odd part `h = 0`, `b = 1` vs `h = 1`, `b = 0` | `h + b` kept | `oddR (routeExpr prB e1) == some 1`, `oddR (routeExpr pr e1) == some 1` (M4, M5 caught) |
| zero log part (HypB through stage 2a; `logs = []`) | complete certificate `⟨baseInt A, h + b, []⟩` | `logsR3 (routeExpr3 prN pr2S e1) == some 0` |
| zero `w` (HypK corpus entry, `w = 0`) | kept | `k0`, `k1` guards |
| zero derivation | S-E2 needs `(ev x)′ = 1`: no realization has the zero derivation (`x_deriv`) | S-E2's hypothesis |
| characteristic `p` | `C` has characteristic 0 (hypothesis of every `Holds`); `ℚ(x)` | the hypothesis |
| inputs outside the call-site shape | S-E2 holds for **any** `A` and any `ev` with `x′ = 1`, with no curve, no `P` and no `B`; `baseInt_check` for any `A` | the statements' generality |
| the unreachable fallback of `baseInt` | never taken | S-E1; mutant M2 listed equivalent |
| `HypK`'s `.base` | reads HypB's amended meaning; its complete certificate is HypB's over `K(x)` (v2) | `HypKResult.holdsA_iff`'s `base` case (P10 caught); `HypBFull.val_toK`; the probe's `.base` guards (N1–N5) |
| answers that are not `integral` (v2) | no complete certificate | S-E7c; the `fullCert.isNone` guards (X1, X2) |
| stage-2a odd part with `b ≠ 0` (v2) | `w = h + b` | `wR3 (routeExpr3 prN pr2SB e1) == some 1` (X3) |

Each row was checked against S-E2/S-E3's own hypotheses: they assume only `x_deriv`, `const` and `[IsAlgClosed C] [CharZero C]`, which every `Holds` already assumes.

### 3. Honest-input controls

The amendment adds no reject exit and no refusal. The honest `A ≠ 0` inputs (`e1`, `e2`, `b1`, `b2`, `k1`, `k2`) are answered `integral`, with their complete certificates; they are not refused.

### 4. No unstated signatures

Every definition has a stated lemma:
- `baseInt`: S-E1, S-E2;
- `fullCert`, `toK` (v2): S-E7a–S-E7d, for all six families;
- `val`, `HoldsA`: S-E3–S-E6.

### 5. Path coverage

Every Hyp-family `integral` constructor on every router, through the run with untrusted producers (nothing hand-supplied as a stage output):

| router / route | constructor | `A ≠ 0` test | `A = 0` control |
|---|---|---|---|
| `routeExpr` `.hyp` | `HypResult.integral` | `e1` (`h = 1, b = 0` and `h = 0, b = 1`) | `e0` |
| `routeExpr3` `.base (.base (.hyp …))` | the same | `e1` | — |
| `routeExpr3` normalized `.hyp` | the same | `e2` (`a = x²(x³+1)`, `g = x`) | — |
| `routeExpr2` `.hypB` | `stage2a (.integral …)` | `e1` with `pr2S` | — |
| `routeExpr2` `.hypB` | `integralLog` | `b1` | `b0` (corpus `hypB … m:702`) |
| `routeExpr3` normalized `.hypB` | `integralLog` | `b2` | — |
| `routeExpr2` `.hypK` | `integralLogK` | `k1` | `k0` (corpus `hypK … m:746`) |
| `routeExpr3` normalized `.hypK` | `integralLogK` | `k2` | — |
| `routeExpr3` normalized `.hypB` (v2) | `stage2a (.integral …)` | `e2` with `pr2S` | — |
| entry point `rischHypK` (v2) | `.base (.stage2a (.integral …))`, `.base (.integralLog …)` | `e1`'s and `b1`'s routed inputs (the review's probe, extended) | refusal (no producer) |
| entry points `rischTor`, `rischJac`, `rischK` (v2) | `.base …` / `.jac …` | `e1`'s routed input | — |

- (v2, N-3) `HypKResult.base` is unreachable on the routers (they pass empty stage-2a and ℚ-log producers to HypK), and reachable from `rischHypK`, `rischTor`, `rischJac` and `rischK` with stage-2a or ℚ-log producers. It is now tested there.
- **Against the README:** line 71's claim is the one this amendment repairs. The trig paragraph (lines 110–113) counts answers, and its counts are unchanged.

### 6. Stand-ins

None. The producers in the path tests offer certificates as the corpus producers do (witnesses). The stored parts are `toH`'s, as an honest front end writes them. `baseInt` is computed.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the even part's certificate does not pass v1's check, or the run's `risch` on the base tower does not answer `integral` | `baseInt_check` |
| the even part's certificate's value is not `A` in some realization | `certVal_baseInt` |
| the amended meaning is weaker or stronger than the signed-off one (an `integral` answer's reading changes) | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` |
| an entry point's `integral` answer fails the amended meaning | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA` |
| an `integral` answer has no complete certificate, or its value is not the source's (v2: every family, any producers) | `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`, `rischTor_fullCert`, `rischJac_fullCert`, `rischK_fullCert`, `HypKResult.fullCert_val` |
| a complete certificate is given off the `integral`-kind answers (v2, M-2) | `HypResult.fullCert_isSome_iff`, `HypBResult.fullCert_isSome_iff`, `HypKResult.fullCert_isSome_iff`, `TorResult.fullCert_isSome_iff`, `JacResult.fullCert_isSome_iff`, `KResult.fullCert_isSome_iff` |
| HypB's certificate read over `K(x)` changes its value (v2, M-1) | `HypBFull.val_toK` |
| Tor's, Jac's or JacK's meaning changes (v2, L-1) | `TorResult.holdsA_iff`, `JacResult.holdsA_iff`, `KResult.holdsA_iff` |
| the normalized answer, read on the original curve, loses the even part | `rischHyp_norm_origA` |
| a routed reading changes (F6, E7–E8, Q6) | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` |
| no realization exists (item 10): the amended meaning is vacuous | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` (the existence conjunct is the signed-off one, taken by Iff.rfl; it is proved by the signed-off bridges `hyp_bridge`, `hyp_bridge_norm`, `hypK_bridge`) |
| a verdict changes (rule 14) | `rischHyp_soundA` (the run is main's `rischHyp`; no run is redefined) |

Output: see "Commands run" (`check_failure_sites.py`).

### 8. Mutation table (the shared harness, `--strict-listings`)

`python3 scripts/mutate_common.py ~/scratch/adr11A/mutants.json --root ~/scratch/wt-hyp-even --strict-listings` (v2). The spec has 34 helpers `sorry`'d, 24 `#guard`-mode mutants and 12 proofs-on mutants:
- v1's M1–M13 and P1–P10;
- the review's X1–X3 (its `extra.json`, verbatim);
- v2's N1–N8 (HypK's `.base` delegation, the `toK` lift, Tor/Jac/JacK's `fullCert`), P11 and P12.

Printed table:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (10.6 s)
M1 baseInt always empty: 29 #guard failures, 0 other errors -> caught
M2 baseInt's unreachable branch gives a non-empty certificate: 0 #guard failures, 0 other errors -> survives (equivalent: unreachable: risch on the base tower always answers integral (S-E1 baseInt_check, from G0F.risch_base_integral); no input reaches the fallback)
M3 Hyp fullCert drops the even part: 4 #guard failures, 0 other errors -> caught
M4 Hyp fullCert odd part h only: 1 #guard failures, 0 other errors -> caught
M5 Hyp fullCert odd part b only: 2 #guard failures, 0 other errors -> caught
M6 Hyp fullCert none: 8 #guard failures, 0 other errors -> caught
M7 HypB stage2a fullCert drops the even part: 7 #guard failures, 0 other errors -> caught
M8 HypB stage2a fullCert none: 14 #guard failures, 0 other errors -> caught
M9 HypB integralLog fullCert drops the even part: 3 #guard failures, 0 other errors -> caught
M10 HypB integralLog fullCert drops the logs: 3 #guard failures, 0 other errors -> caught
M11 HypK fullCert drops the even part: 2 #guard failures, 0 other errors -> caught
M12 HypK fullCert drops the logs: 1 #guard failures, 0 other errors -> caught
M13 HypK fullCert none: 4 #guard failures, 0 other errors -> caught
X1 Hyp fullCert some on notElementary: 1 #guard failures, 0 other errors -> caught
X2 HypB fullCert some on notElementaryLog: 2 #guard failures, 0 other errors -> caught
X3 HypB stage2a fullCert odd part h only: 1 #guard failures, 0 other errors -> caught
N1 HypK fullCert none on .base: 7 #guard failures, 0 other errors -> caught
N2 toK drops the log terms: 1 #guard failures, 0 other errors -> caught
N3 toK reads w as 0: 1 #guard failures, 0 other errors -> caught
N4 toK doubles the coefficients: 1 #guard failures, 0 other errors -> caught
N5 toK swaps a and b: 1 #guard failures, 0 other errors -> caught
N6 Tor fullCert none on .base: 3 #guard failures, 0 other errors -> caught
N7 Jac fullCert none on .base: 2 #guard failures, 0 other errors -> caught
N8 JacK fullCert none on .jac: 1 #guard failures, 0 other errors -> caught
summary: 23 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (12.6 s)
P1 Hyp HoldsA drops the even part: 0 #guard failures, 4 other errors -> caught (proofs on)
P2 Hyp HoldsA odd part h only: 0 #guard failures, 4 other errors -> caught (proofs on)
P3 HypB HoldsA drops the even part: 0 #guard failures, 3 other errors -> caught (proofs on)
P4 HypB HoldsA drops the logs: 0 #guard failures, 3 other errors -> caught (proofs on)
P5 HypK HoldsA drops the even part: 0 #guard failures, 3 other errors -> caught (proofs on)
P6 HypFull.val drops certVal: 0 #guard failures, 4 other errors -> caught (proofs on)
P7 HypBFull.val drops certVal: 0 #guard failures, 6 other errors -> caught (proofs on)
P8 HypKFull.val drops certVal: 0 #guard failures, 4 other errors -> caught (proofs on)
P9 HypBFull.val log sign: 0 #guard failures, 4 other errors -> caught (proofs on)
P10 HypK base case reads HypB's signed-off meaning: 0 #guard failures, 2 other errors -> caught (proofs on)
P11 Tor HoldsA drops the no-generator conjunct: 0 #guard failures, 1 other errors -> caught (proofs on)
P12 HypKFull.val log sign: 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 12 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **M2 (equivalent):** `baseInt`'s fallback branch is unreachable. `risch Tower.base A` answers `integral` for every `A` (S-E1).
- The proofs-on mutants (P1–P12) mutate the Prop-valued meanings and values. Each is caught by the S-E3 proofs failing: weaker evidence than a `#guard` (harness rule 8), as expected for meanings.

### 9. Corpus reach

The amendment changes no answer. Its reach claim is "every Hyp-family `integral` answer gets a complete certificate". This is measured through the Lean entry points on the path tests (item 5), not through a prototype. The trig corpus's 78 entries have `A = 0` (conservativity).

### 10. Non-vacuity

The amended meanings quantify over realizations, as the signed-off ones do. That a realization exists is the routed readings' existence conjunct. It is unchanged (S-E6's proofs take it by `Iff.rfl`) and proved by the signed-off bridges. Failure-site row "no realization exists" above.

### 11. Routing conservativity

No routing change. The verdict guards above run the signed-off routers with producers, and `fullCert` does not enter the run.

### 12. Negative controls are non-vacuous

- The rejected base certificates are near the honest one: `⟨x², [], []⟩` is off by a factor of 2 from `x²/2`, and the empty certificate claims `∫x = 0` and `∫1/x = 0`. Each is false, and `checkTowerIntegral` rejects it on content.
- The `A = 0` controls are corpus entries answered by the same routes as the tests. They differ only by the even part `x`.

### 13. Implementations of a level's questions

Not applicable (no level questions).

### 14. Statement check in `ci.yml`

At build: `Test/Adr11AStatements.lean` and `scripts/test_adr11A_statements.py` (negative controls) join `fullsuite.sh` and `ci.yml`'s trust-base self-tests step in the same merge.
- (v2, review L-2) `Test/Adr11AStatements.lean` **pins the three amended bodies by `Iff.rfl`**, as the draft tests do. The existing statement checks cite `.Holds` by name and would not see a body change.
- Its negative-control script mutates a body (drops `certVal`) and shows the pin fails.

## Stages, estimates, stop triggers

Lean lines including tests. Calibration as ADRs 0040–0042: ×2 on the rows marked "comp.".

| stage | content | first guess | calibrated |
|---|---|---|---|
| A-b1 port | D-E1–D-E3 into `Risch/Hyp/Defs.lean`, `Risch/Hyp/LogCert.lean`, `Risch/HypK/LogCert.lean` (the bodies replaced, decision 2); v2's `fullCert` for Tor, Jac and JacK beside their definitions; S-E1–S-E7 beside the soundness theorems. The v2 draft is 580 lines, all proved; the draft-only `HoldsA`/`…ReadsA` definitions and their `↔` lemmas (about 150 lines) become the `Holds` bodies and rewrites | 450–600 | 450–600 (no comp.) |
| A-b2 `risch_base_integral` below `Hyp/Sound` | v2 (L-3): shown in scratch (Appendix C). `NLM/Sound.lean`'s `PsiX` section moves verbatim to a new module importing `Risch.Hyp.Split`, `Risch.Hyp.Field`, `Risch.Tower.Uniqueness`; `NLM/Sound.lean` and the new home of `risch_base_integral` import it. No signed-off declaration moves. Full names kept (`Risch.NLM.Core.*`, `Risch.G0F.risch_base_integral`), so lemma-map RISCH-180 stays valid (re-review L-1). | 40–100 | 40–100 (no comp.) |
| A-b3 downstream patches | proofs that unfold the `integral` bodies: H8, H8′, G3, M4, W5′/W5″'s proofs, the route and trig corollaries (about 12 files cite them); Tor/Jac/JacK's soundness (expected unchanged, L-1); `Test/HypLogGenControl.lean` (the restated forms are in the draft tests) | 50–150 (comp.) | 100–300 |
| A-b4 tests | `Test/Adr11A.lean` (Appendix B, 412 lines with the review's probe; narrow imports: `Risch.Route.Run3`, `Risch.Tor.Run`, `Risch.Jac.Sound`, `Risch.JacK.SoundK`, `Risch.G0F.Total` until A-b2; 10.2 s and 3.8 GB with the draft) | 410 | 410 |
| A-b5 statement check | `Test/Adr11AStatements.lean` (pins the three bodies, L-2), `scripts/test_adr11A_statements.py` (negative controls: a body mutated, and a pinned statement weakened); lemma-map rows; the mutation spec re-targeted at the library (harness rule 10); `fullsuite.sh`/`ci.yml` (item 14); README clause | 300–450 | 300–450 (no comp.) |
| **total** | | **1,250–1,710** | **1,300–1,860** |

The total grew from v1's 890–1,520. v1's A-b1 and A-b4 were priced on a 297-line draft and 216 lines of tests. v2 measures 580 and 412: the six families' certificate lemmas (M-1) and the review's tests (M-2, the probe) roughly doubled both. The review's own guess for M-1 alone was 60–150.

Timebox for the build: 1 day. Past it, stop and report.

Stop triggers (stop and report to the lead):
- **A-S1:** the port needs a change to a signed-off definition or statement other than the three `Holds` bodies (for example, a soundness theorem's statement, `certVal`, `checkTowerIntegral`, or a router).
- **A-S2 (stands, review L-3):** `risch_base_integral` cannot be proved below `Hyp/Sound` without moving a signed-off declaration. Appendix C shows the planned move compiles in scratch.
- **A-S3:** any verdict guard in `Test/` changes, or any `Test/` file's expected answer changes (rule 14).
- **A-S4:** `Test/Adr11A.lean` exceeds `run_tests.py`'s 300 s default or the 6,144 MB cap.

## Commands run (v1: 2026-11-19; v2: 2026-11-20)

Unless noted, from `~/scratch/wt-hyp-even` (`e41e9424`, branch `hyp-even-part`).

- `git worktree add ~/scratch/wt-hyp-even -b hyp-even-part origin/main`; `.lake/packages` symlinked from `~/risch`; `.lake/build` copied from `~/scratch/wt-drift`.
  - `git diff --stat 298376ed HEAD -- Risch`: 21 files, all added under `Risch/G5/`.
- `lake env lean ~/scratch/adr11A/lean/DraftHypA.lean`: exit 0, no output.
- `cat DraftHypA.lean TestsHypA.lean > AllHypA.lean; /usr/bin/time lake env lean AllHypA.lean`:
  - exit 0, `6.00 s 3431788 KB`;
  - no error or warning; all `#guard`s pass;
  - 15 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`;
  - `grep -c sorry AllHypA.lean`: `0`.
- Mutation harness, as item 8: exit 0 (table there).
  - A first run exited 1: the listing keys were the full mutant names instead of `M2`/`P10`, which the harness reported as two orphan listings. P10 was listed as a survivor but was caught.
  - The spec was corrected (keys `M2`; P10's listing removed) and re-run.
  - One `#guard` (`baseInt 1`) was added before the final run.
- `python3 scripts/check_failure_sites.py notes/decisions/0011-amendment-A-even-part.md --section "7. Failure-site table" --draft ~/scratch/adr11A/lean/DraftHypA.lean` (v2), exit 0:

  ```
  ok   row the even part's certificate does not pass v1's check, or the run's `risch` on the base tower does not answer `integral`: baseInt_check
  ok   row the even part's certificate's value is not `A` in some realization: certVal_baseInt
  ok   row the amended meaning is weaker or stronger than the signed-off one (an `integral` answer's reading changes): HypResult.holdsA_iff, HypBResult.holdsA_iff, HypKResult.holdsA_iff
  ok   row an entry point's `integral` answer fails the amended meaning: rischHyp_soundA, rischHypB_soundA, rischHypK_soundA
  ok   row an `integral` answer has no complete certificate, or its value is not the source's (v2: every family, any producers): rischHyp_fullCert, rischHypB_fullCert, rischHypK_fullCert, rischTor_fullCert, rischJac_fullCert, rischK_fullCert, HypKResult.fullCert_val
  ok   row a complete certificate is given off the `integral`-kind answers (v2, M-2): HypResult.fullCert_isSome_iff, HypBResult.fullCert_isSome_iff, HypKResult.fullCert_isSome_iff, TorResult.fullCert_isSome_iff, JacResult.fullCert_isSome_iff, KResult.fullCert_isSome_iff
  ok   row HypB's certificate read over `K(x)` changes its value (v2, M-1): HypBFull.val_toK
  ok   row Tor's, Jac's or JacK's meaning changes (v2, L-1): TorResult.holdsA_iff, JacResult.holdsA_iff, KResult.holdsA_iff
  ok   row the normalized answer, read on the original curve, loses the even part: rischHyp_norm_origA
  ok   row a routed reading changes (F6, E7–E8, Q6): hypReads_iff, hypBReads_iff, hypKReads_iff
  ok   row no realization exists (item 10): the amended meaning is vacuous: hypReads_iff, hypBReads_iff, hypKReads_iff, hyp_bridge, hyp_bridge_norm, hypK_bridge
  ok   row a verdict changes (rule 14): rischHyp_soundA, rischHyp
  failure-site check passed (12 rows, draft /home/claude/scratch/adr11A/lean/DraftHypA.lean)
  ```
- Import closure (Python over `import` lines): `Risch.NLM.Sound` and `Risch.G0F.Total` import `Risch.Hyp.Sound` and `Risch.Hyp.LogSound`, and `Risch.Hyp.Sound` does not import `Risch.NLM.Sound` (A-b2).
- `grep -rln 'HypResult\|hypReads\|hypBReads\|hypKReads\|HypRealization' Risch/Analytic`: no output (the analytic layer).
- `grep -rn 'HypResult.Holds\|HypBResult.Holds\|HypKResult.Holds' Risch Test`: besides the definitions, a docstring in `Risch/Route/Run.lean` and `Test/HypLogGenControl.lean:86-92` (A-b3).
- **v2 (2026-11-20)**, from `~/scratch/wt-hyp-even` (`e41e9424`, `main` unchanged since v1; `git fetch` shows `origin/main` at `e41e9424`):
  - `lake env lean DraftHypA.lean`: exit 0, no output.
  - `cat DraftHypA.lean TestsHypA.lean > AllHypA.lean; /usr/bin/time lake env lean AllHypA.lean`:
    - exit 0, `10.20 s 3837652 KB`;
    - no error or warning; all 73 `#guard`s pass;
    - 31 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`;
    - `grep -c sorry`: `0`.
  - `/usr/bin/time lake env lean LowBaseInt.lean` (Appendix C): exit 0, `2.30 s 3338624 KB`; `risch_base_integral` uses `[propext, Classical.choice, Quot.sound]`. One linter warning (an unused `[CharZero C]` section variable in the copied `X_transcendental`, as in its source).
  - Import closure of `Risch.Hyp.Sound` (Python over `import` lines): it contains `Risch.Hyp.Split` and `Risch.Hyp.Field` (the `PsiX` section's other needs, `Risch.Rational.*` and `Risch.Tower.Uniqueness`, are below them), and not `Risch.NLM.Basic`/`Kummer`. `grep -n 'psiX\|hasLF_psiX\|eq_psiX_iota' notes/decisions/0028*.md`: no output.
  - Mutation harness, item 8: exit 0.
  - Failure sites, item 7: exit 0, 12 rows.
  - The route-family audit's commands are in `notes/research/hyp-even-part/audit/REPORT.md`.
- From the A7 scope (`origin/main` `f7941712`): `count_A.py` over `Test/RouteNorm0*.lean`, with stored `A = 0` in 30 + 11 + 37 entries, and its negative control.

## Appendix A: the Lean draft v2 (`notes/research/hyp-even-part/lean/DraftHypA.lean`, verbatim; scratch copy `~/scratch/adr11A/lean/`; v1 is in git at `24a6016f`)

```lean
import Risch.Route.Run3
import Risch.HypK.Run
import Risch.Hyp.LogSound
import Risch.G0F.Total
import Risch.Tor.Run
import Risch.Jac.Sound
import Risch.JacK.SoundK

/-!
# ADR 0011 amendment A (draft v1): the Hyp-family routes integrate the even part

The Hyp, HypB and HypK entry points (ADRs 0011, 0013, 0015), and the routes that call them
(ADR 0014's `routeExpr`, ADR 0017's `routeExpr2`, ADR 0024's normalized `routeExpr3`), certify an
antiderivative of the odd part `B·y` only: every `integral` meaning reads
`srcVal = ev A + (odd part's antiderivative)′`, with the even part `A ∈ ℚ(x)` left as an
integrand. This amendment integrates `A` by v1's `risch` on the base tower (always `integral`:
`G0F.risch_base_integral`) and makes its certificate part of the answer's certificate, so the
amended meaning is `srcVal = (∫A + odd part's antiderivative)′`, with no `ev A` left.

- **D-E1** `baseInt A`: `risch Tower.base A`'s certificate (canonical: a function of `A`, which is
  problem data computed from `e`; rule 9c).
- **D-E2** the full certificates `HypFull`, `HypBFull`, `HypKFull` and the projections `fullCert`
  (the answer's complete certificate), with their values `fullVal`.
- **D-E3** the amended meanings `HoldsA` (at build: the bodies of the signed-off `Holds`,
  names kept).
- **S-E1** `baseInt_check`; **S-E2** `certVal_baseInt`; **S-E3** `holdsA_iff` (×3: the amended
  meaning is equivalent to the signed-off one in every realization); **S-E4** the entry points'
  soundness under the amended meaning; **S-E5** W5 on the original curve, amended;
  **S-E6** the routed readings (`hypReads`, `hypBReads`, `hypKReads`) unchanged up to `↔`.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Route
open scoped Differential

/-! ## D-E1: the even part's certificate -/

/-- **D-E1.** The even part's antiderivative certificate: v1's `risch` on the base tower `ℚ(x)`.
It always answers `integral` (`baseInt_check`); the other branches are unreachable and give the
empty certificate. -/
def baseInt (A : Lvl 0) : TowerIntegralCert Tower.base A :=
  match risch Tower.base A with
  | .integral ic _ => ic
  | _ => ⟨0, [], []⟩

/-- **S-E1.** `baseInt A` passes v1's check, for every `A`. -/
theorem baseInt_check (A : Lvl 0) : checkTowerIntegral Tower.base A (baseInt A) = true := by
  obtain ⟨ic, h, hr⟩ := Risch.G0F.risch_base_integral A
  unfold baseInt
  rw [hr]
  exact h

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E2.** For any ring hom `ev : ℚ(x) → L` with `(ev x)′ = 1` into a differential field whose
`C` is constant, the even part's certificate value is `ev A`: `(∫A)′ = A`. -/
theorem certVal_baseInt (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hψ : ∀ a, ev (Tower.base.D a) = (ev a)′ := fun a => by
    rw [chain_rule0 ev a, hx, mul_one]
  rw [checkTowerIntegral_sound_gen (C := C) Tower.base (baseInt A) (baseInt_check A) ev hψ hconst]
  unfold certVal
  congr

/-! ## D-E2: the answers' complete certificates -/

/-- **D-E2 (Hyp).** The complete certificate of a Hyp `integral` answer: the even part's
certificate and the odd part's antiderivative coefficient `h + b` (the antiderivative is
`∫A + (h + b)·y`). -/
structure HypFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  odd : Lvl 0

/-- **D-E2 (HypB).** `∫A + w·y + Σ c·(log(a + b y) − log(a − b y))`. -/
structure HypBFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : Lvl 0
  logs : List LogTerm

/-- **D-E2 (HypK).** As HypB over `K(x)`. -/
structure HypKFull (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : LvlK K 0
  logs : List (LogTermK K)

/-- **D-E2.** A Hyp answer's complete certificate (`integral` only). -/
def _root_.Risch.Hyp.HypResult.fullCert {inp : HypInput} : HypResult inp → Option (HypFull inp)
  | .integral c .. => some ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | _ => none

/-- **D-E2.** A HypB answer's complete certificate (`integral`-kind answers only; `stage2a`'s
`integral` as an empty log part). -/
def _root_.Risch.Hyp.HypBResult.fullCert {inp : HypInput} : HypBResult inp → Option (HypBFull inp)
  | .stage2a (.integral c ..) => some ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩
  | .integralLog c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2 (v2, review M-1).** HypB's complete certificate read over `K(x)`: `w` and the log
terms' `a`, `b` by `ofQ`, the rational coefficients cast into `K`. -/
def HypBFull.toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (f : HypBFull inp) : HypKFull K inp :=
  ⟨f.base, Risch.G0K.ofQ f.w, f.logs.map fun l => ⟨((l.c : ℚ) : K), Risch.G0K.ofQ l.a, Risch.G0K.ofQ l.b⟩⟩

/-- **D-E2 (v2, review M-1).** A HypK answer's complete certificate: on `.base r` (HypB's answer,
reachable from `rischHypK` with stage-2a or `ℚ`-log producers) HypB's, read over `K(x)`; on
`integralLogK` its own. -/
def _root_.Risch.HypK.HypKResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert.map HypBFull.toK
  | .integralLogK c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2 (v2, review M-1).** Tor's (ADR 0020): its `integral` answers are HypK's (`.base`). -/
def _root_.Risch.Tor.TorResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Tor.TorResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** Jac's (ADR 0023): its `integral` answers are Tor's (`.base`). -/
def _root_.Risch.Jac.JacResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Jac.JacResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** JacK's (ADR 0027): its `integral` answers are Jac's (`.jac`). -/
def _root_.Risch.JacK.KResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.JacK.KResult K inp → Option (HypKFull K inp)
  | .jac r => r.fullCert
  | _ => none

/-- **D-E2.** The value in a realization of a complete certificate's antiderivative,
differentiated: `(∫A)′ + ((h + b)·y)′`. -/
noncomputable def HypFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.odd * R.y)′

/-- **D-E2.** `(∫A)′ + (w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
noncomputable def HypBFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypBFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.w * R.y)′ +
    (f.logs.map fun l => ((l.c : ℚ) : L) *
      (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
        Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **D-E2.** As `HypBFull.val`, with `evK`. -/
noncomputable def HypKFull.val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypKFull K inp) : L :=
  certVal C R.ev f.base + (R.evK f.w * R.y)′ +
    (f.logs.map fun l => R.evK (LvlK.const l.c) *
      (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
        Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-! ## D-E3: the amended meanings -/

/-- **D-E3 (Hyp; at build, the body of `HypResult.Holds`).** `integral`: the source names no
generator, and it is the derivative of the complete certificate's antiderivative. -/
def _root_.Risch.Hyp.HypResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- **D-E3 (HypB; at build, the body of `HypBResult.Holds`).** `notElementaryLog` unchanged. -/
def _root_.Risch.Hyp.HypBResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.HoldsA R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypBFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- **D-E3 (HypK; at build, the body of `HypKResult.Holds`).** -/
def _root_.Risch.HypK.HypKResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.HoldsA R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypKFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .refused .. => True

/-! ## S-E3: equivalent to the signed-off meanings -/

/-- **S-E3 (Hyp).** In every realization, the amended meaning is the signed-off one. -/
theorem HypResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | integral c h hb =>
    simp only [HypResult.HoldsA, HypResult.Holds, HypFull.val, map_add,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementary c h hl => exact Iff.rfl
  | refused why => exact Iff.rfl

/-- **S-E3 (HypB).** -/
theorem HypBResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L)
    (r : HypBResult inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | stage2a r => exact HypResult.holdsA_iff R r
  | integralLog c h =>
    simp only [HypBResult.HoldsA, HypBResult.Holds, HypBFull.val, HypLogCert.logVal,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementaryLog c c₂ h hl => exact Iff.rfl
  | refused why whyLog => exact Iff.rfl

/-- **S-E3 (HypK).** -/
theorem HypKResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact HypBResult.holdsA_iff R.toHypRealization r
  | integralLogK c h =>
    simp only [HypKResult.HoldsA, HypKResult.Holds, HypKFull.val, HypLogCertK.logValK,
      certVal_baseInt R.ev R.x_deriv R.const]
  | refused why whyLog whyK => exact Iff.rfl

/-! ## D-E3′/S-E3′ (v2, review L-1): Tor, Jac, JacK, whose `integral` answers are HypK's -/

/-- **D-E3′ (Tor's T7, ADR 0020; at build its text is unchanged: `.base` cites `HypKResult.Holds`).** -/
def _root_.Risch.Tor.TorResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C L) : Risch.Tor.TorResult K inp → Prop
  | .base r => r.HoldsA R
  | .notElementaryTor .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- **S-E3′ (Tor).** -/
theorem TorResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact HypKResult.holdsA_iff R r
  | notElementaryTor c h => exact Iff.rfl
  | refused why whyLog whyK whyT => exact Iff.rfl

section TypeZero

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

/-- **D-E3′ (Jac's J12, ADR 0023; at build unchanged in text).** -/
def _root_.Risch.Jac.JacResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C₀ L₀) : Risch.Jac.JacResult K inp → Prop
  | .base r => r.HoldsA R
  | .notElementaryJac .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L₀ R.srcVal
  | .refused .. => True

/-- **S-E3′ (Jac).** -/
theorem JacResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact TorResult.holdsA_iff R r
  | notElementaryJac c h => exact Iff.rfl
  | refused r whyJ => exact Iff.rfl

/-- **D-E3′ (JacK's K11, ADR 0027; at build unchanged in text).** -/
def _root_.Risch.JacK.KResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C₀ L₀) : Risch.JacK.KResult K inp → Prop
  | .jac r => r.HoldsA R
  | .notElementaryK .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L₀ R.srcVal
  | .refused .. => True

/-- **S-E3′ (JacK).** -/
theorem KResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | jac r => exact JacResult.holdsA_iff R r
  | notElementaryK c h => exact Iff.rfl
  | refused r why => exact Iff.rfl

end TypeZero

/-! ## S-E4: the entry points, under the amended meaning -/

/-- **S-E4 (H8 amended).** -/
theorem rischHyp_soundA (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).HoldsA R :=
  (HypResult.holdsA_iff R _).2 (rischHyp_sound prod inp R)

/-- **S-E4 (G3 amended).** -/
theorem rischHypB_soundA (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).HoldsA R :=
  (HypBResult.holdsA_iff R _).2 (rischHypB_sound prodA prodL inp R)

/-- **S-E4 (M4 amended).** -/
theorem rischHypK_soundA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).HoldsA R :=
  (HypKResult.holdsA_iff R _).2 (rischHypK_sound prodA prodL prodK inp R)

/-! ## S-E7 (v2, review M-1(c)): the complete certificates, for every family -/

omit [IsAlgClosed C] in
/-- **S-E7a.** `toK` keeps the value: HypB's complete certificate read over `K(x)` has, in a
realization over `K`, the value it has over `ℚ(x)`. -/
theorem HypBFull.val_toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypBFull inp) :
    HypKFull.val R (f.toK (K := K)) = HypBFull.val R.toHypRealization f := by
  simp only [HypKFull.val, HypBFull.val, HypBFull.toK, R.agree, List.map_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, R.agree, map_ratCast]

omit [IsAlgClosed C] in
/-- **S-E7b (Hyp).** Wherever the amended meaning holds, a complete certificate's value is the
source: `fullCert r = some f → srcVal = (∫A + (h + b)·y)′`. -/
theorem HypResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp)
    (h : r.HoldsA R) {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by
  cases r with
  | integral c hc hb =>
    simp only [HypResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementary c hc hl => simp [HypResult.fullCert] at hf
  | refused why => simp [HypResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (HypB).** -/
theorem HypBResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypBResult inp)
    (h : r.HoldsA R) {f : HypBFull inp} (hf : r.fullCert = some f) :
    R.srcVal = HypBFull.val R f := by
  cases r with
  | stage2a r =>
    cases r with
    | integral c hc hb =>
      simp only [HypBResult.fullCert, Option.some.injEq] at hf
      subst hf
      rw [show HypBFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩ =
          HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩ by
        simp [HypBFull.val, HypFull.val]]
      exact h.2
    | notElementary c hc hl => simp [HypBResult.fullCert] at hf
    | refused why => simp [HypBResult.fullCert] at hf
  | integralLog c hc =>
    simp only [HypBResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementaryLog c c₂ hc hl => simp [HypBResult.fullCert] at hf
  | refused why whyLog => simp [HypBResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (HypK).** Including `.base` (HypB's certificate, read over `K(x)`). -/
theorem HypKResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) (h : r.HoldsA R) {f : HypKFull K inp}
    (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [HypBFull.val_toK]
    exact HypBResult.fullCert_val R.toHypRealization r h hg
  | integralLogK c hc =>
    simp only [HypKResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | refused why whyLog whyK => simp [HypKResult.fullCert] at hf

omit [IsAlgClosed C] in
/-- **S-E7b (Tor).** -/
theorem TorResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact HypKResult.fullCert_val R r h hf
  | notElementaryTor c hc => simp [Risch.Tor.TorResult.fullCert] at hf
  | refused why whyLog whyK whyT => simp [Risch.Tor.TorResult.fullCert] at hf

/-- **S-E7c.** `fullCert` is `some` exactly on the `integral`-kind answers (Hyp). -/
theorem HypResult.fullCert_isSome_iff {inp : HypInput} (r : HypResult inp) :
    r.fullCert.isSome ↔ ∃ c hc hb, r = .integral c hc hb := by
  cases r with
  | integral c hc hb => exact ⟨fun _ => ⟨c, hc, hb, rfl⟩, fun _ => rfl⟩
  | notElementary c hc hl => simp [HypResult.fullCert]
  | refused why => simp [HypResult.fullCert]

/-- **S-E7c (HypB).** -/
theorem HypBResult.fullCert_isSome_iff {inp : HypInput} (r : HypBResult inp) :
    r.fullCert.isSome ↔
      (∃ c hc hb, r = .stage2a (.integral c hc hb)) ∨ ∃ c hc, r = .integralLog c hc := by
  rcases r with ((c | c | why) | c | c | why)
  · exact ⟨fun _ => .inl ⟨c, ‹_›, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]
  · exact ⟨fun _ => .inr ⟨c, ‹_›, rfl⟩, fun _ => rfl⟩
  · simp [HypBResult.fullCert]
  · simp [HypBResult.fullCert]

/-- **S-E7c (HypK).** -/
theorem HypKResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : HypKResult K inp) :
    r.fullCert.isSome ↔
      (∃ r', r = .base r' ∧ r'.fullCert.isSome) ∨ ∃ c hc, r = .integralLogK c hc := by
  cases r with
  | base r => simp [HypKResult.fullCert]
  | integralLogK c hc => exact ⟨fun _ => .inr ⟨c, hc, rfl⟩, fun _ => rfl⟩
  | refused why whyLog whyK => simp [HypKResult.fullCert]

/-- **S-E7c (Tor).** -/
theorem TorResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Tor.TorResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Tor.TorResult.fullCert]

/-- **S-E7c (Jac).** -/
theorem JacResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Jac.JacResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Jac.JacResult.fullCert]

/-- **S-E7c (JacK).** -/
theorem KResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.JacK.KResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .jac r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.JacK.KResult.fullCert]

/-- **S-E7d (entry points: Hyp).** For any producers and in every realization, a complete
certificate of `rischHyp`'s answer has the source as its value. -/
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) :
    R.srcVal = HypFull.val R f :=
  HypResult.fullCert_val R _ (rischHyp_soundA prod inp R) hf

/-- **S-E7d (HypB).** -/
theorem rischHypB_fullCert (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) :
    R.srcVal = HypBFull.val R f :=
  HypBResult.fullCert_val R _ (rischHypB_soundA prodA prodL inp R) hf

/-- **S-E7d (HypK).** -/
theorem rischHypK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) {f : HypKFull K inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) : R.srcVal = HypKFull.val R f :=
  HypKResult.fullCert_val R _ (rischHypK_soundA prodA prodL prodK inp R) hf

/-- **S-E7d (Tor).** -/
theorem rischTor_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (inp : HypInput) (R : HypRealizationK K inp C L)
    {f : HypKFull K inp} (hf : (Risch.Tor.rischTor prodA prodL prodK prodT inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  TorResult.fullCert_val R _
    ((TorResult.holdsA_iff R _).2 (Risch.Tor.rischTor_sound prodA prodL prodK prodT inp R)) hf

section TypeZero'

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

omit [IsAlgClosed C₀] in
/-- **S-E7b (Jac).** -/
theorem JacResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact TorResult.fullCert_val R r h hf
  | notElementaryJac c hc => simp [Risch.Jac.JacResult.fullCert] at hf
  | refused r whyJ => simp [Risch.Jac.JacResult.fullCert] at hf

omit [IsAlgClosed C₀] in
/-- **S-E7b (JacK).** -/
theorem KResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) (h : r.HoldsA R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | jac r => exact JacResult.fullCert_val R r h hf
  | notElementaryK c hc => simp [Risch.JacK.KResult.fullCert] at hf
  | refused r why => simp [Risch.JacK.KResult.fullCert] at hf

/-- **S-E7d (Jac).** -/
theorem rischJac_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (inp : HypInput) (R : HypRealizationK K inp C₀ L₀)
    {f : HypKFull K inp}
    (hf : (Risch.Jac.rischJac prodA prodL prodK prodT prodR b inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  JacResult.fullCert_val R _
    ((JacResult.holdsA_iff R _).2 (Risch.Jac.rischJac_sound prodA prodL prodK prodT prodR b inp R)) hf

/-- **S-E7d (JacK).** -/
theorem rischK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (bK : Risch.JacK.KBounds) (inp : HypInput)
    (R : HypRealizationK K inp C₀ L₀) {f : HypKFull K inp}
    (hf : (Risch.JacK.rischK prodA prodL prodK prodT prodR b bK inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  KResult.fullCert_val R _
    ((KResult.holdsA_iff R _).2
      (Risch.JacK.rischK_sound prodA prodL prodK prodT prodR b bK inp R)) hf

end TypeZero'

/-! ## S-E5: W5 on the original curve, amended -/

/-- **S-E5 (W5 amended).** Hyp's normalized answer read on the original curve `y² = a`: the
antiderivative `∫A + ((h + b)/g)·y`. -/
theorem rischHyp_norm_origA {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C L) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = certVal C R.ev (baseInt s.A) +
          (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
    | .refused _ => True := by
  have h := rischHyp_norm_orig (C := C) hq prod s s₀ R
  rw [certVal_baseInt R.ev R.x_deriv R.const]
  exact h

/-! ## S-E6: the routed readings -/

variable (C) in
/-- `hypReads` with the amended meaning. -/
def hypReadsA (inp : HypInput) (r : HypResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0014's F6, ADR 0024's Q6).** The routed Hyp reading is unchanged up to `↔`. -/
theorem hypReads_iff (inp : HypInput) (r : HypResult inp) (v : L) :
    hypReadsA C inp r v ↔ hypReads C inp r v := by
  unfold hypReadsA hypReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypResult.holdsA_iff R r

variable (C) in
/-- `hypBReads` with the amended meaning. -/
def hypBReadsA (inp : HypInput) (r : HypBResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypBReads_iff (inp : HypInput) (r : HypBResult inp) (v : L) :
    hypBReadsA C inp r v ↔ hypBReads C inp r v := by
  unfold hypBReadsA hypBReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypBResult.holdsA_iff R r

variable (C) in
/-- `hypKReads` with the amended meaning. -/
def hypKReadsA (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypKReads_iff (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) :
    hypKReadsA C o inp r v ↔ hypKReads C o inp r v := by
  unfold hypKReadsA hypKReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypKResult.holdsA_iff R r

end Risch.Hyp.EvenPart
```

## Appendix B: the tests v2 (`notes/research/hyp-even-part/lean/TestsHypA.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0011 amendment A (draft v1): tests (appended to `DraftHypA.lean`) -/

namespace Risch.Hyp.EvenPart.Tests

open Risch Risch.Run Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Route Risch.G0K
open Risch.Hyp.EvenPart
open scoped Differential

local notation "X" => Lvl.x 0

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

/-! ## D-E1 sanity: `baseInt` on the degenerate and honest even parts -/

/-- A base certificate's shape: `v`, the number of log terms and of root sums. -/
def shape {A : Lvl 0} (c : TowerIntegralCert Tower.base A) : Lvl 0 × ℕ × ℕ :=
  (c.v, c.logs.length, c.roots.length)

-- `A = x`: `∫A = x²/2` (honest, a polynomial part).
#guard shape (baseInt X) == (X ^ 2 / 2, 0, 0)
#guard checkTowerIntegral Tower.base X (baseInt X)
-- `A = 0` (degenerate): the empty certificate, so the trig corpus's certificates gain nothing.
#guard shape (baseInt 0) == (0, 0, 0)
#guard checkTowerIntegral Tower.base 0 (baseInt 0)
-- `A = 1` (a constant): `∫A = x`.
#guard shape (baseInt 1) == (X, 0, 0)
-- `A = 1/x`: one log term `1·log x`.
#guard shape (baseInt X⁻¹) == (0, 1, 0)
#guard (baseInt X⁻¹).logs.map (fun p => (p.1, decide (p.2 = X))) == [(1, true)]
#guard checkTowerIntegral Tower.base X⁻¹ (baseInt X⁻¹)
-- `A = 1/(x² + 1)`, `A = 1/(x² − 2)`: a root sum each (non-rational residues).
#guard shape (baseInt (1 / (X ^ 2 + 1))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 + 1)) (baseInt (1 / (X ^ 2 + 1)))
#guard shape (baseInt (1 / (X ^ 2 - 2))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 - 2)) (baseInt (1 / (X ^ 2 - 2)))
-- Negative controls (rule 9): S-E1's check is not vacuous. A wrong or empty certificate for
-- `A = x` is rejected (`⟨x², [], []⟩` is off by a factor 2; the empty one claims `∫x = 0`).
#guard checkTowerIntegral Tower.base X ⟨X ^ 2, [], []⟩ == false
#guard checkTowerIntegral Tower.base X ⟨0, [], []⟩ == false
#guard checkTowerIntegral Tower.base X⁻¹ ⟨0, [], []⟩ == false

/-! ## The routes (A ≠ 0 tests and the A = 0 controls) -/

/-- `x³ + 1`, `x³ − 1` (as `Expr` and as `Lvl 0`). -/
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
def P3m : Expr := .add (.zpow .x 3) (.rat (-1))
def P3v : Lvl 0 := X ^ 3 + 1
def P3mv : Lvl 0 := X ^ 3 - 1
/-- `√a` as a radical node. -/
def sq (a : Expr) : Expr := .exp (.mul (.rat (1 / 2)) (.log a))

/-- Hyp: `e1 = x + (√(x³+1))′`, `e2` the same with radicand `x²(x³+1)` (normalized: `P = x³+1`,
`g = x`), `e0` the control (`A = 0`). -/
def e1 : Expr := .add .x (.mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3))
def e2 : Expr :=
  .add .x (.mul (.mul (.rat (3 / 2)) (.mul .x (.inv P3))) (sq (.mul (.zpow .x 2) P3)))
def e0 : Expr := .mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3)

/-- HypB: corpus entry `hypB:1.1.3.2 … m:702` (`1/(x·√(x³+1))`, `Test/Route2HypB01.lean`) as the
control, `+ x` (`A = x`), and its normalized twin (radicand `x²(x³+1)`: `1/√(x²(x³+1))`). -/
def b0 : Expr := .zpow (.mul .x (sq P3)) (-1)
def b1 : Expr := .add .x b0
def b2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3)) (-1))

/-- HypK: corpus entry `hypK:1.1.3.2 … m:746` (`1/(x·√(x³−1))`, `Test/Route2HypK01.lean`) as the
control, `+ x`, and its normalized twin. -/
def k0 : Expr := .zpow (.mul .x (sq P3m)) (-1)
def k1 : Expr := .add .x k0
def k2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3m)) (-1))

/-- Hyp's certificate for `B = P′/(2P)` on `y² = x³+1`: Bézout `1·P − (x/3)·P′ = 1`, `h = 1`,
`b = 0`. -/
def hcert : HypCert := ⟨1, -(X / 3), 1, .sol 0⟩
/-- The same antiderivative with `h = 0`, `b = 1` (`L(1) = P′ = 2·c_r`, `c_r = B·P = 3x²/2`):
the odd part `h + b` must keep `b`. -/
def hcertB : HypCert := ⟨1, -(X / 3), 0, .sol 1⟩
/-- HypB's log certificate (the corpus entry's, verbatim). -/
def bcert : HypLogCert := ⟨1, -(X / 3), 0, [⟨1 / 3, -1, 1⟩]⟩
/-- HypK's (the corpus entry's `hkC`, verbatim). -/
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
def kcert : HypLogCertK (QF (-1)) :=
  ⟨-1, (1 : Lvl 0) * X ^ 1 / 3, cc (⟨0, 0⟩ : QF (-1)),
    [⟨(⟨0, 1 / 3⟩ : QF (-1)), cc (⟨1, 0⟩ : QF (-1)), cc (⟨0, -1⟩ : QF (-1))⟩]⟩

/-- The stored part from `toH` on the problem's own source (what an honest front end writes). -/
def stored (q : XYProblem) : Option HypStored := (toH q.a q.src.f).map fun u => ⟨u.a, u.b⟩

/-- Untrusted producers: each offers its certificate only for its curve. -/
def pr : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcert) else none⟩
def pr2B : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, none, bcert) else none,
   fun _ => none, fun _ => none⟩
def prB : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcertB) else none⟩
/-- HypB with a stage-2a certificate: `rischHypB` answers `.stage2a (.integral …)`. -/
def pr2S : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, some hcert, bcert) else none,
   fun _ => none, fun _ => none⟩
/-- HypB with the stage-2a certificate `h = 0, b = 1` (v2, review M-2: X3). -/
def pr2SB : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, some hcertB, bcert) else none,
   fun _ => none, fun _ => none⟩
def prN : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr2K : Producers2 :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3mv then (stored q).map fun s => (s, { d := -1, c := kcert }) else none,
   fun _ => none⟩

/-- A routed answer's tag, its stored `A` (is it `0`?), and the complete certificate's base
shape. -/
def fullR {e : Expr} : Routed e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .hyp _ _ _ _ s r => ("hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .direct _ => ("direct", false, none)
  | _ => ("other", false, none)

def fullR2 {e : Expr} : Routed2 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR r; ("base " ++ t.1, t.2)
  | .hypB _ _ _ _ s r => ("hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | _ => ("other", false, none)

def fullR3 {e : Expr} : Routed3 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR2 r; ("base " ++ t.1, t.2)
  | .hyp _ _ _ _ s r => ("norm hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypB _ _ _ _ s r => ("norm hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("norm hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)

/-- The odd part of a Hyp answer's complete certificate is the signed-off one (`h + b`). -/
def oddR {e : Expr} : Routed e → Option (Lvl 0)
  | .hyp _ _ _ _ _ r => r.fullCert.map (·.odd)
  | _ => none

/-- HypB's complete certificate's `w` (v2, M-2: the stage-2a odd part `h + b`). -/
def wR3 {e : Expr} : Routed3 e → Option (Lvl 0)
  | .base (.hypB _ _ _ _ _ r) | .hypB _ _ _ _ _ r => r.fullCert.map (·.w)
  | _ => none

/-- The HypB/HypK complete certificates' log parts (count), and HypB's `w`. -/
def logsR3 {e : Expr} : Routed3 e → Option ℕ
  | .base (.hypB _ _ _ _ _ r) | .hypB _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | .base (.hypK _ _ _ _ _ _ r) | .hypK _ _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | _ => none

-- Hyp, plain route (ADR 0014's `routeExpr`): `A = x`, `∫A = x²/2`, odd part `1·y` unchanged.
#guard fullR (routeExpr pr e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr pr e1) == some 1
#guard (routeExpr pr e1).verdict == some true
-- `h = 0`, `b = 1`: the odd part is `h + b = 1`.
#guard fullR (routeExpr prB e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr prB e1) == some 1
-- HypB answering through stage 2a (`.stage2a (.integral …)`): `∫A` and no log part.
#guard fullR3 (routeExpr3 prN pr2S e1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2S e1) == some 0
-- v2 (review M-2, X3): stage 2a with `h = 0`, `b = 1`: the odd part `w = h + b = 1`.
#guard fullR3 (routeExpr3 prN pr2SB e1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard wR3 (routeExpr3 prN pr2SB e1) == some 1
#guard wR3 (routeExpr3 prN pr2S e1) == some 1
-- v2 (review M-2): the normalized HypB through stage 2a.
#guard fullR3 (routeExpr3 prN pr2S e2) == ("norm hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2S e2) == some 0
-- … reached through `routeExpr3`'s `.base`:
#guard fullR3 (routeExpr3 pr pr2B e1) == ("base base hyp", false, some (X ^ 2 / 2, 0, 0))
-- Hyp, normalized route (ADR 0024): `A = x`.
#guard fullR3 (routeExpr3 pr pr2B e2) == ("norm hyp", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 pr pr2B e2).verdict == some true
-- Control: `A = 0`, the base certificate empty, the odd part as before.
#guard fullR (routeExpr pr e0) == ("hyp", true, some (0, 0, 0))
#guard oddR (routeExpr pr e0) == some 1
-- HypB (ADR 0017's `routeExpr2`): `A = x`; the control is the corpus entry (`A = 0`).
#guard fullR3 (routeExpr3 prN pr2B b1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b1) == some 1
#guard fullR3 (routeExpr3 prN pr2B b0) == ("base hypB", true, some (0, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b0) == some 1
-- HypB, normalized:
#guard fullR3 (routeExpr3 prN pr2B b2) == ("norm hypB", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2B b2).verdict == some true
-- HypK (ADR 0017): `A = x`; the control is the corpus entry.
#guard fullR3 (routeExpr3 prN pr2K k1) == ("base hypK", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2K k1) == some 1
#guard fullR3 (routeExpr3 prN pr2K k0) == ("base hypK", true, some (0, 0, 0))
-- HypK, normalized:
#guard fullR3 (routeExpr3 prN pr2K k2) == ("norm hypK", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2K k2).verdict == some true

/-! ## v2 (review M-2): no complete certificate off the `integral`-kind answers -/

/-- Stage 2a's `notElementary` certificate for `1/y` on `y² = x³ + 1` (`Test/HypChecks.lean`). -/
def hcertNE : HypCert := ⟨1, -(X / 3), 0, .incons [1]⟩
/-- `x + 1/√(x³+1)`: `A = x`, `notElementary` (`Test/HypChecks.lean:58`). -/
def inpNE : HypInput := ⟨P3v, .add .x (.inv .y), X, 1 / P3v⟩
def kindH {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused _ => "refused"
#guard kindH (rischHyp (fun _ => some hcertNE) inpNE) == "notElementary"
#guard (rischHyp (fun _ => some hcertNE) inpNE).fullCert.isNone
#guard kindH (rischHyp (fun _ => none) inpNE) == "refused"
#guard (rischHyp (fun _ => none) inpNE).fullCert.isNone
-- HypB through stage 2a's `notElementary` (with `A = x`):
#guard (rischHypB (fun _ => some hcertNE) (fun _ => none) inpNE).fullCert.isNone
/-- ADR 0013's `notElementaryLog` example (`Test/HypLogChecks.lean`, copied). -/
def aS : Lvl 0 := X ^ 3 / 6 + 2 * X ^ 2 - X + 5 / 3
def inpS : HypInput := ⟨P3v, .mul .x (.inv (.mul (.add (.rat 2) (.neg .x)) .y)), 0, X / ((2 - X) * P3v)⟩
def cS : HypLogCert := ⟨1, -X / 3, 0, [⟨1/9, aS, X + 1⟩]⟩
def remS : HypCert := ⟨1, -X / 3, 0, .incons [1]⟩
def kindB {inp : HypInput} : HypBResult inp → String
  | .notElementaryLog .. => "notElementaryLog"
  | _ => "other"
#guard kindB (rischHypB (fun _ => some remS) (fun _ => some cS) inpS) == "notElementaryLog"
#guard (rischHypB (fun _ => some remS) (fun _ => some cS) inpS).fullCert.isNone
-- … and with `A = x` (the same certificates: they read `B` only):
def inpSx : HypInput := ⟨P3v, .add .x inpS.src, X, inpS.B⟩
#guard kindB (rischHypB (fun _ => some remS) (fun _ => some cS) inpSx) == "notElementaryLog"
#guard (rischHypB (fun _ => some remS) (fun _ => some cS) inpSx).fullCert.isNone
-- HypK on a refusal (no producer at all):
#guard (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inpNE).fullCert.isNone

/-! ## Proved tests -/

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The Hyp input of `e1`'s routed problem, written out (`P = x³+1`, `A = x`). -/
def inp1 : HypInput := ⟨P3v, .x, X, 0⟩

/-- **The complete certificate's value is the derivative of `x²/2 + y`** for `A = x` and odd
part `1` (S-E2 at an instance: the amended meaning names `∫A` explicitly). -/
theorem val_e1 (R : HypRealization inp1 C L) :
    HypFull.val R ⟨baseInt inp1.A, 1⟩ = R.ev X + R.y′ := by
  simp only [HypFull.val, map_one, one_mul]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inp1.A]; rfl

/-- The even part's certificate is not the empty one when `A ≠ 0`: dropping it from the meaning
changes it (the empty certificate's value is `0`, not `ev x`). -/
theorem certVal_zero_ne (ev : Lvl 0 →+* L) (hx : (ev X)′ = 1)
    (hc : ∀ c : C, (algebraMap C L c)′ = 0) :
    certVal C ev (⟨0, [], []⟩ : TowerIntegralCert Tower.base X) ≠ certVal C ev (baseInt X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  rw [certVal_baseInt ev hx hc]
  simp only [certVal, map_zero, List.map_nil, List.sum_nil, add_zero]
  intro h
  have := congrArg (fun z : L => z′) h.symm
  simp only [Derivation.map_zero, hx] at this
  exact one_ne_zero this

/-- v2 (review M-2): a proved value test for HypB: with `A = x`, `w = 0` and the corpus log term
`(1/3)·(log(−1 + y) − log(−1 − y))`, the value is `x + (1/3)·((log u)′ − (log σu)′)`. -/
def inpB : HypInput := ⟨P3v, .x, X, 0⟩
theorem val_b (R : HypRealization inpB C L) :
    HypBFull.val R ⟨baseInt inpB.A, 0, [⟨1 / 3, -1, 1⟩]⟩ =
      R.ev X + ((1 / 3 : ℚ) : L) * (Differential.logDeriv (R.ev (-1) + R.ev 1 * R.y) -
        Differential.logDeriv (R.ev (-1) - R.ev 1 * R.y)) := by
  simp only [HypBFull.val, map_zero, zero_mul, add_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inpB.A]
  rfl

/-- v2 (review M-2): the same for HypK, with `evK` and a coefficient in `K`. -/
theorem val_k (R : HypRealizationK (QF (-1)) inpB C L) (c : QF (-1)) (a b : LvlK (QF (-1)) 0) :
    HypKFull.val R ⟨baseInt inpB.A, 0, [⟨c, a, b⟩]⟩ =
      R.ev X + R.evK (LvlK.const c) * (Differential.logDeriv (R.evK a + R.evK b * R.y) -
        Differential.logDeriv (R.evK a - R.evK b * R.y)) := by
  simp only [HypKFull.val, map_zero, zero_mul, add_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inpB.A]
  rfl

/-! v2 (review L-2): the amended bodies, pinned (as `Test/HypLogGenControl.lean` pins F5's). The
statement check `Test/Adr11AStatements.lean` will carry these at build. -/

example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hb) :
    HypResult.HoldsA R (.integral c h hb) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl

example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.HoldsA R (.integralLog c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.w * R.y)′ +
        (c.logs.map fun l => ((l.c : ℚ) : L) *
          (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
            Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum) := Iff.rfl

example {inp : HypInput} (R : HypRealizationK (QF (-1)) inp C L) (c : HypLogCertK (QF (-1))) (h) :
    HypKResult.HoldsA R (.integralLogK c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.evK c.w * R.y)′ +
        (c.logs.map fun l => R.evK (LvlK.const l.c) *
          (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
            Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum) := Iff.rfl

/-! v2 (review L-1): `Test/HypLogGenControl.lean`'s two `integralLog` lemmas, restated with the
amended clause (to replace lines 86–88, 97–108 at build); `new_notElementaryLog_false` is
unchanged (decision 4). The mutated source check's input: `.gen 0` with `A = B = 0`. -/
def Ig : HypInput := ⟨P3v, .gen 0, 0, 0⟩
def cg : HypLogCert := ⟨1, -X / 3, 0, []⟩

/-- The amended clause, without its no-generator conjunct, holds for the mutated run's answer. -/
theorem old_integralLog_holdsA (R : HypRealization Ig C L) :
    R.srcVal = HypBFull.val R ⟨baseInt Ig.A, cg.w, cg.logs⟩ := by
  simp only [HypBFull.val]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const Ig.A]
  change (0 : L) = R.ev 0 + (R.ev 0 * R.y)′ + ([] : List L).sum
  simp

omit [IsAlgClosed C] in
/-- The amended clause, with the conjunct, is false in every realization. -/
theorem new_integralLog_falseA (R : HypRealization Ig C L) :
    ¬ (Ig.src.hasGen = false ∧ R.srcVal = HypBFull.val R ⟨baseInt Ig.A, cg.w, cg.logs⟩) :=
  fun h => absurd h.1 (by decide)

end Risch.Hyp.EvenPart.Tests

/-! # The review's probe (`~/scratch/review-adr11A/Probe.lean`, P1–P5), kept as a permanent test
of the stage-2a path (v2, review M-1(d)). P1's second guard asserted the defect (`isSome ==
some false`); after M-1's fix it is `some true` (the one changed expectation). Extended with Tor,
Jac and JacK's complete certificates and HypK's `.base (.integralLog …)` path. -/
namespace Risch.Hyp.EvenPart.ReviewProbe
open Risch Risch.Run Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Route Risch.Tor
open Risch.Hyp.EvenPart Risch.Hyp.EvenPart.Tests
local notation "X" => Lvl.x 0

/-- The Hyp input that `routeExpr pr e1` answers (A = x). -/
def inpE1 : Option HypInput :=
  match routeExpr pr e1 with
  | .hyp p _ _ _ s _ => some (p.toHyp s)
  | _ => none
#guard inpE1.isSome
#guard (inpE1.map (·.A)) == some X

def kindK {inp : HypInput} : HypKResult (QF (-1)) inp → String
  | .base (.stage2a (.integral ..)) => "base stage2a integral"
  | .base (.integralLog ..) => "base integralLog"
  | .base _ => "base other"
  | .integralLogK .. => "integralLogK"
  | .refused .. => "refused"

-- P1: rischHypK as an entry point (any producers): an `integral`-kind answer through `.base`.
#guard (inpE1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp)) == some "base stage2a integral"
-- v2: its complete certificate is HypB's, read over `K(x)` (was `some false`: the defect).
#guard (inpE1.map fun inp => (rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.isSome) == some true
#guard (inpE1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => decide (f.w = Risch.G0K.ofQ 1))) == some (some true)
-- … while the HypB answer inside has one:
#guard (inpE1.map fun inp => (rischHypB (fun _ => some hcert) (fun _ => none) inp).fullCert.isSome) == some true

-- P2: rischTor wraps it in `.base`; v2: Tor, Jac and JacK carry the complete certificate.
def kindT {inp : HypInput} : TorResult (QF (-1)) inp → String
  | .base r => "base " ++ kindK r
  | _ => "other"
#guard (inpE1.map fun inp => kindT (rischTor (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) inp)) == some "base base stage2a integral"
#guard (inpE1.map fun inp => ((rischTor (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((Risch.Jac.rischJac (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) ⟨0, 0, 0⟩ inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))
#guard (inpE1.map fun inp => ((Risch.JacK.rischK (K := QF (-1)) (fun _ => some hcert) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) ⟨0, 0, 0⟩ ⟨0, 0⟩ inp).fullCert.map fun f => shape f.base)) == some (some (X ^ 2 / 2, 0, 0))

-- P3: negative control of the probe: with no stage-2a producer, HypK refuses (not `.base`), and
-- no family has a complete certificate.
#guard (inpE1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inp)) == some "refused"
#guard (inpE1.map fun inp => (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => none) (fun _ => none) inp).fullCert.isNone) == some true

-- v2: HypK's `.base (.integralLog …)` path (a `ℚ`-log producer), on `b1`'s routed input (`A = x`):
-- the log term read over `K(x)` (coefficient `1/3 ∈ K`, `a`, `b` by `ofQ`), `w = ofQ 0`.
def inpB1 : Option HypInput :=
  match routeExpr3 prN pr2B b1 with
  | .base (.hypB p _ _ _ s _) => some (p.toHyp s)
  | _ => none
#guard (inpB1.map (·.A)) == some X
#guard (inpB1.map fun inp => kindK (rischHypK (K := QF (-1)) (fun _ => none) (fun _ => some bcert) (fun _ => none) inp)) == some "base integralLog"
#guard (inpB1.map fun inp => ((rischHypK (K := QF (-1)) (fun _ => none) (fun _ => some bcert) (fun _ => none) inp).fullCert.map fun f =>
    (shape f.base, decide (f.w = Risch.G0K.ofQ 0),
      f.logs.map fun l => (decide (l.c = ((1 / 3 : ℚ) : QF (-1))), decide (l.a = Risch.G0K.ofQ (-1)), decide (l.b = Risch.G0K.ofQ 1))))) ==
  some (some ((X ^ 2 / 2, 0, 0), true, [(true, true, true)]))

-- P4: degenerate A: a non-polynomial even part with both log and root sum parts
#guard checkTowerIntegral Tower.base (X⁻¹ + 1 / (X ^ 2 + 1) + X ^ 3) (baseInt (X⁻¹ + 1 / (X ^ 2 + 1) + X ^ 3))
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 + 1) ^ 2) (baseInt (1 / (X ^ 2 + 1) ^ 2))
#guard checkTowerIntegral Tower.base (1 / (X ^ 3 - 2 * X + 7)) (baseInt (1 / (X ^ 3 - 2 * X + 7)))
-- P5: the check accepts any constant shift of `v` (an antiderivative up to a constant)
#guard checkTowerIntegral Tower.base X ⟨X ^ 2 / 2 + 5, [], []⟩
end Risch.Hyp.EvenPart.ReviewProbe

#print axioms Risch.Hyp.EvenPart.baseInt_check
#print axioms Risch.Hyp.EvenPart.certVal_baseInt
#print axioms Risch.Hyp.EvenPart.HypResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypKResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_soundA
#print axioms Risch.Hyp.EvenPart.rischHypB_soundA
#print axioms Risch.Hyp.EvenPart.rischHypK_soundA
#print axioms Risch.Hyp.EvenPart.rischHyp_fullCert
#print axioms Risch.Hyp.EvenPart.rischHypB_fullCert
#print axioms Risch.Hyp.EvenPart.rischHypK_fullCert
#print axioms Risch.Hyp.EvenPart.rischTor_fullCert
#print axioms Risch.Hyp.EvenPart.rischJac_fullCert
#print axioms Risch.Hyp.EvenPart.rischK_fullCert
#print axioms Risch.Hyp.EvenPart.HypBFull.val_toK
#print axioms Risch.Hyp.EvenPart.HypKResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.KResult.fullCert_isSome_iff
#print axioms Risch.Hyp.EvenPart.TorResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.JacResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.KResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_norm_origA
#print axioms Risch.Hyp.EvenPart.hypReads_iff
#print axioms Risch.Hyp.EvenPart.hypBReads_iff
#print axioms Risch.Hyp.EvenPart.hypKReads_iff
#print axioms Risch.Hyp.EvenPart.Tests.val_e1
#print axioms Risch.Hyp.EvenPart.Tests.certVal_zero_ne
#print axioms Risch.Hyp.EvenPart.Tests.val_b
#print axioms Risch.Hyp.EvenPart.Tests.val_k
#print axioms Risch.Hyp.EvenPart.Tests.old_integralLog_holdsA
#print axioms Risch.Hyp.EvenPart.Tests.new_integralLog_falseA
```

## Appendix C (v2, review L-3): `risch_base_integral` below `Hyp.Sound` (`notes/research/hyp-even-part/lean/LowBaseInt.lean`, verbatim)

`NLM/Sound.lean`'s lines 6 to the end of its `PsiX` section, verbatim, then `G0F.risch_base_integral`'s proof, verbatim. It imports only `Risch.Hyp.Split`, `Risch.Hyp.Field` and `Risch.Tower.Uniqueness`.

```lean
import Risch.Hyp.Split
import Risch.Hyp.Field
import Risch.Tower.Uniqueness

/-!
# ADR 0028 stage X4b (part 2): X-S7's `integral` case

`C(X) → L`, `X ↦ X` (`psiX`; `X` is transcendental over the algebraically closed constants `C`),
with `(ψ g)′ = ψ(dg/dX)`; every `ψ(r)` has a Liouville form in `L` (`hasLF_psiX`: Hermite reduction
and the Rothstein–Trager identity over `C`, as Hyp's `hasLF_psi`); any embedding of `ℚ(x)` with
`x ↦ X` factors through it (`eq_psiX_iota`). So the run's `integral` holds (`integral_holds`):
X-S1's realization, X-S3's identity, and Liouville forms for `v′`, `c₀·ρ(t)′/ρ(t)` and `w`, H8.
X-S7 itself (`runG0X_sound`) also needs the `notElementary` case (next part).
-/

namespace Risch.NLM.Core

open Risch Risch.Hyp Risch.RT Polynomial
open scoped Differential

universe u

section PsiX

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {X : L} (hX : X′ = 1)
include hconst hX

/-- `X` with `X′ = 1` is transcendental over the constants `C` (algebraically closed). -/
lemma X_transcendental : Transcendental C X := by
  intro halg
  have hint : IsIntegral C X := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C X hdeg
  have h := hX
  rw [← hc, hconst] at h
  exact zero_ne_one h

/-- The embedding `C(X) → L`, `X ↦ X`. -/
noncomputable def psiX : RatFunc C →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval X).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => X_transcendental hconst hX ⟨_, hp, h⟩

lemma psiX_algebraMap (p : C[X]) :
    psiX hconst hX (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval X p := by
  rw [psiX, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma psiX_X : psiX hconst hX RatFunc.X = X := by
  rw [← RatFunc.algebraMap_X, psiX_algebraMap, aeval_X]

lemma psiX_C (c : C) : psiX hconst hX (RatFunc.C c) = algebraMap C L c := by
  rw [← RatFunc.algebraMap_C, psiX_algebraMap, aeval_C]

lemma psiX_deriv (g : RatFunc C) : (psiX hconst hX g)′ = psiX hconst hX (ratDeriv g) := by
  rw [ratFunc_deriv_eq (psiX hconst hX) (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [psiX_C, hconst]), psiX_X, hX, mul_one]

/-- **Every `r ∈ C(X)` has a Liouville form in `L`** (Hyp's `hasLF_psi`, for `psiX`). -/
lemma hasLF_psiX (r : RatFunc C) : HasLF L (psiX hconst hX r) := by
  classical
  obtain ⟨g, h, hr, hsq, -, -⟩ := exists_hermite_aux r.denom r.denom_ne_zero r.num
  rw [RatFunc.num_div_denom] at hr
  set D := h.denom
  have hD0 : D ≠ 0 := h.denom_ne_zero
  set A := h.num % D
  set q := h.num / D
  have hh : h = algebraMap C[X] (RatFunc C) q + algebraMap C[X] (RatFunc C) A /
      algebraMap C[X] (RatFunc C) D := by
    have hDι := RatFunc.algebraMap_ne_zero hD0
    have e := RatFunc.num_div_denom h
    rw [show h.num = D * q + A from (EuclideanDomain.div_add_mod h.num D).symm, map_add,
      map_mul] at e
    rw [← e]
    change _ / algebraMap C[X] (RatFunc C) D = _
    field_simp
  have hlog : ∃ s : Finset C, algebraMap C[X] (RatFunc C) A / algebraMap C[X] (RatFunc C) D =
      ∑ a ∈ s, RatFunc.C a * (algebraMap C[X] (RatFunc C) (derivative (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    by_cases hA0 : A = 0
    · exact ⟨∅, by rw [hA0, map_zero, zero_div, Finset.sum_empty]⟩
    have hdeg : A.natDegree < D.natDegree :=
      natDegree_lt_natDegree hA0 (EuclideanDomain.mod_lt _ hD0)
    have hcop : IsCoprime A D := by
      have := (RatFunc.isCoprime_num_denom h).add_mul_left_left (-(h.num / D))
      rwa [show h.num + D * -(h.num / D) = A by
        show _ = h.num % D
        rw [EuclideanDomain.mod_eq_sub_mul_div]; ring] at this
    have hR0 : rtResultantMath A D ≠ 0 :=
      rtResultantMath_ne_zero hD0 (EuclideanDomain.mod_lt _ hD0) hcop
    refine ⟨(rtResultantMath A D).roots.toFinset, rt_identity hD0 hsq hdeg _ fun r' hr' => ?_⟩
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C)
      (K := AlgebraicClosure C)).2 r'
    refine ⟨a, ?_, rfl⟩
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap C _).injective, Polynomial.coe_aeval_eq_eval] at hr'
    rw [Multiset.mem_toFinset, mem_roots hR0]
    exact hr'
  obtain ⟨s, hs⟩ := hlog
  obtain ⟨Q, hQ⟩ := exists_derivative_eq q
  have hrr : r = ratDeriv (g + algebraMap C[X] (RatFunc C) Q) +
      ∑ a ∈ s, RatFunc.C a * (ratDeriv (algebraMap C[X] (RatFunc C) (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    rw [hr, hh, hs, ratDeriv_add, ratDeriv_algebraMap, hQ, add_assoc]
    congr 2
    apply Finset.sum_congr rfl; intro a _; rw [ratDeriv_algebraMap]
  set e := s.equivFin
  refine ⟨Fin s.card, inferInstance, fun i => algebraMap C L (e.symm i), fun i => hconst _,
    fun i => psiX hconst hX (algebraMap C[X] (RatFunc C) (logArg A D (e.symm i))),
    psiX hconst hX (g + algebraMap C[X] (RatFunc C) Q), ?_⟩
  rw [hrr, map_add, psiX_deriv, add_comm, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  simp only [Equiv.symm_apply_apply]
  rw [map_mul, psiX_C, map_div₀, ← psiX_deriv]
  rfl

/-- Any embedding of `ℚ(x)` with `x ↦ X` is `psiX ∘ iota`. -/
lemma eq_psiX_iota (φ : Lvl 0 →+* L) (hφ : φ (Lvl.x 0) = X) (g : Lvl 0) :
    φ g = psiX hconst hX (iota g) := by
  have h : φ = (psiX hconst hX).comp iota := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens, iota_x, psiX_X]
      exact hφ
  rw [h, RingHom.comp_apply]

end PsiX

end Risch.NLM.Core

namespace Risch.Hyp.EvenPart.Low
open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-- `G0F.risch_base_integral`'s proof, verbatim, compiled below `Hyp.Sound` (A-S2 / L-3). -/
lemma risch_base_integral (g : Lvl 0) :
    ∃ ic h, risch Tower.base g = .integral ic h := by
  cases hr : risch Tower.base g with
  | integral ic h => exact ⟨ic, h, rfl⟩
  | unknown r =>
    exact absurd hr (risch_ne_unknown_of_logTower Tower.base trivial g r)
  | invalidTower w =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    exact absurd IsRegularTower.base hs
  | notElementary =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    have : CharZero L :=
      charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) L).injective
    have hX : (ρ.ρ (Lvl.x 0))′ = 1 := by
      rw [← ρ.deriv]; simp
    exfalso
    apply (show ¬ HasElementaryIntegralAnyConstants L (ρ.ρ g) from hs)
    rw [Risch.NLM.Core.eq_psiX_iota ρ.const hX ρ.ρ rfl g]
    exact (Risch.Hyp.hasElementaryIntegral_of_hasLF
      (Risch.NLM.Core.hasLF_psiX ρ.const hX _)).anyConstants

end Risch.Hyp.EvenPart.Low
#print axioms Risch.Hyp.EvenPart.Low.risch_base_integral
```
