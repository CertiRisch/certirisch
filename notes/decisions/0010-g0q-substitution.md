# ADR 0010: G0-Q through the substitution `θ = e^{qx}` or `θ = log x`

**Date:** 2026-11-09
**Status:** **Signed off as at `ffc0bb4` (lead, 2026-11-09).** In the lead's words: "definitions
E1–E6, statements J1–J10, Route B, rule 2′ as the stated exception with rule 3 as signed off, the
q ≠ 0 clause (kept, documented), the log-case statement of J6/J10, the residual-risk table and the
stages with their timeboxes and stop triggers." Next: S1–S5 straight through, code via
`gate_merge.sh` after `preflight.sh`; the front end's tests run by hand before any front-end
merge, with the result stated; report at the end, or at any stop trigger or timebox. (Draft v2
followed the independent review, `notes/reviews/2026-11-09-adr10.md`, and the lead's answers;
no definition or statement changed from v1: Appendix A is byte-identical to v1's.)
- This is the follow-up recorded in ADR 0009 (lead's answer 6, 2026-11-08): "the substitution
  lemma: its own ADR, after S5". ADR 0009's S5 is merged (`a515d90`).
- **It proposes a different route from the one ADR 0009 sketched** ("Decision 4": a descent
  lemma for log extensions via `Risch.liouville`). The route proposed here (B) needs no new
  mathematical lemma, reaches the same 25 corpus entries, and also allows `x` in the integrand.
  The sketched route (A) is recorded as the alternative under "Decisions proposed". **The lead
  chose route B** (2026-11-09, answer 1).
- Draft: `~/scratch/adr10/v2/Draft.lean` (Appendix A; identical to v1's), tests
  `~/scratch/adr10/v2/Tests.lean` (Appendix B; v1's plus the review's three killing tests);
  commands: Appendix C. Branch `adr10-subst`.
- **v1 → v2** (review R1–R6, "Review of draft v1"): rule 2′ stated as the one exception to ADR
  0009's rule 2, with the step-0 evaluation rule, and S4 bound to ADR 0009's rule 3 as signed
  off (Decision 4); three tests added (R2); the route table's log-case cell corrected (R3); the
  conservative reason for rejecting constants in step 0 (R4); S4 refuses inputs the prototype
  crashed on (R5); S5's README sentence (R6).

## Build log

All five stages were built on 2026-11-09, on branch `g0sub` (worktree `~/scratch/wt-g0sub`, from
`main` at `f5d0a52`), in the order S1–S5 without stopping. No stop trigger fired. Each stage came
in well inside its timebox (2, 3, 2, 2 and 2 days) and its line estimate.

- **S1: done.** `Risch/G0/Sub/Defs.lean` (208 lines) holds E1–E6 verbatim from Appendix A.
  `Risch/G0/Sub/Source.lean` (239 lines) proves J1, J2, J3 and J8. The tests:
  `Test/G0SubChecks.lean` is Appendix B verbatim (52 `#guard`s, 1 `example`, R2's three killing
  tests included), and `Test/G0SubSource.lean` checks the statements. Estimate 300–800.
  - **J1** is G1's argument with `θ₀` for `x`: `IsParam.realize` on `toG0`'s certificate, then
    `chain_rule0`.
  - **J2's core, `toTS_eval`,** holds for any ring hom, given `x`, `y` and `θ₀` as the images of
    `xImg`, `Y(t)` and `X(t)`. J5 reuses it.
  - **J3** reads `stepOK` at index 0 (`checkSrcS_step0`) and at `i + 1` (`checkSrcS_stepSucc`).
  - **J8** is `checkParam_unique` on `toG0`.
- **S2: done.** `Risch/G0/Sub/Answer.lean` (254 lines) proves J4a, J4a′, J4, J3s, J3b, J6, J7 and
  J9. `Test/G0SubAnswer.lean` holds the statement checks, generated from Appendix A's text.
  Estimate 400–1,000.
  - **J4a's step 0** (`SubRealization.step0`) gives `w·t′ = 1` and the stored step 0, in both
    cases, as sketched:
    - exp case: `ρ z = q·x`, so `(ρ z)′ = q` and `θ₀′ = q·θ₀`;
    - log case: `ρ z = x ≠ 0` (because `x′ = 1`), and `θ₀′ = 1/x`, as the review's item 1
      noted.
  - The later generators follow J3, as in G4a. `toRealization` is the signed-off
    `noncomputable def`.
  - The rest mirror G4, G3, G3b, G6, G7 and G9.
- **S3: done.** `Risch/G0/Sub/Exists.lean` (168 lines) proves J5 and J10, and their statement
  checks are in `Test/G0SubAnswer.lean`. Estimate 200–600.
  - `W = ρ′(w) ≠ 0` (`wS_ne_zero`): `X′ ≠ 0` (`D_X_ne_zero`, regular tower), and `q·X ≠ 0` or
    `z ≠ 0`.
  - `(ρ′ xImg)′ = W` follows from the stored step 0 (`steps_of_deriv`), so `x′ = 1` in
    `Scaled L′ W⁻¹`.
  - `θ₀`'s source equation comes from the stored step 0 again, and the later steps from
    `toTS_eval`, as in G5.
- **Statements and axioms.**
  - **Verbatim:** each of the 15 J declarations is the signed-off text after collapsing
    whitespace (checked by script against Appendix A), and E1–E6 are a verbatim copy of
    Appendix A's lines 20–205.
  - **Statement checks:** `Test/G0SubSource.lean` and `Test/G0SubAnswer.lean` close each
    statement with `@Risch.G0.Sub.<name>` (qualified, since `Risch.G0` has a `toRealization_ρ`
    too).
  - **Axioms:** `scripts/check_axioms.sh`: "axiom audit passed (6816 declarations, 25 CompPoly
    bridge declarations)", 172 of them in `Risch.G0.Sub`, all on `propext`, `Classical.choice`
    and `Quot.sound`.
- **S4: done.** The front end is `scripts/g0q_sub_frontend.py` (285 lines, untrusted) and its
  tests are `scripts/test_g0q_sub_frontend.py`. Estimate 200–500 Python lines.
  - **Rule 3 is ADR 0009's own `crosscheck`,** extended by one optional argument `theta0`
    (`scripts/g0q_frontend.py`, +17 lines). With it, the radicand is read in `θ₀` and step 0 is
    evaluated as the principal `exp(q·x)` or `log x`, its argument not compared. The points, the
    tolerance and every other comparison are unchanged.
  - **The tests: 63 checks, 0 failures.**
    - **Honest inputs:** the 25 entries, `x` in the integrand, `q = 1/2`, `q = 1/3`,
      `∫ √(log x)`, a log step above, R1 (b)'s honest input, `√(eˣ)`, and a step `exp(x + 1)`.
    - **No other corpus entry translates, and none crashes** (all 124 tried).
    - **Refusals (R5):** a constant inside an exp of the radicand, `r/q ∉ ℤ`, `log(2x)`, `x`
      mixed with `eˣ`, exp with log, no exp/log, `e^{x²}`, genus 1, and `√(eˣ)` next to
      `e^{x/2}`.
    - **Forged sources refused by rule 3:** R1 (b)'s wrong translation ("step 1's argument
      differs"), a wrong `θ₀` power in the integrand, a wrong `q`, a wrong power in the
      radicand, and `x` and `θ₀` swapped (log case).
  - **Mutation controls (by hand, in scratch):** skipping every step comparison instead of only
    step 0's crashes the test file, and evaluating the radicand at `x` instead of `θ₀` fails 25
    honest entries. Both are caught.
  - **ADR 0009's front-end tests** (`scripts/test_g0q_frontend.py`, run by hand before this
    merge as recorded in ADR 0009): **56 checks, 0 failures**.
- **S5: done.** The runner is `scripts/run_g0qsubcorpus.py`; it writes `corpus/g0qsub_results.json`,
  `corpus/G0QSUB_RESULTS.md` and `Test/G0SubCorpus.lean`.
  - **T4 holds:** `--rubi ~/scratch/exit/rubi` recomputes the 25 expectations, which are equal
    to the table. The front end translates exactly the 25, and all 25 answer `integral` with
    `checkSrcS` true (24 s of Lean). There is no flip (rule 14).
  - **Stand-ins resolved** (checklist item 6): the corpus run now uses S4's front end, not the
    prototype.
  - **`Test/G0SubCorpus.lean`** (28 s, 3.5 GB peak) holds 25 `#guard`s and S4's Lean-level
    controls:
    - a corrupted certificate gives `certificateRejected`;
    - the stored step 0 as `log(2·X(t))` gives `sourceMismatch`, and the unmodified entry is
      answered;
    - a step `exp(x + 1)` next to `θ₀ = eˣ` passes `checkSrcS` and gives `invalidTower`.
  - **Review R1 (b) has no Lean demonstration (lead, 2026-11-09).** Both were dropped for
    memory:
    - **The first gate failed on them.** It ran on the merge `31fdf37` and FAILED: step "Test
      files" killed this file at 6157 MB against the 6144 MB per-job cap. All other steps
      before it passed. The record is `notes/ci-runs/31fdf37b2b6965b0365f7df3751028cc4c3dcf6d.md`
      in the gate's worktree, copied to `~/scratch/ci-local/records/`; nothing was pushed.
    - **Measured locally** (`/usr/bin/time`):
      - the file with both blocks: 129 s, 10.0 GB;
      - with the wrong translation dropped: 69 s, 7.8 GB;
      - the honest twin's definition alone: 7.8 GB;
      - with both dropped: 27 s, 3.5 GB.
    - **The cost** is `decide +kernel` on the stored level-1 log step's side condition `u ≠ 0`:
      `t⁴ − 2t² + 2` (honest) or `t⁶ − 3t⁴ + 3t²` (wrong; that one also needed
      `maxHeartbeats 4000000`).
    - **The Python suite covers both halves:** `scripts/test_g0q_sub_frontend.py`, run by hand
      before front-end merges. The honest translation passes rule 3, and the wrong one
      (`e^{2x}` written `θ₀³` in step 1's argument only) is refused with "step 1's argument
      differs". The generator `scripts/run_g0qsubcorpus.py` also checks that refusal each time
      it writes the test.
    - **Steps above `θ₀` are covered in Lean** by `Test/G0SubChecks.lean`'s synthetic tests:
      `Pstep` (a log step above, a log tower), review R2's (f) and (g) (a later stored step
      of the wrong kind, or with another argument, rejected), and the log-constant relation
      `Plogexp` (`invalidTower`).
    - **From now on, each new test's peak memory is measured as well as its time before
      gating** (lead, 2026-11-09). The other new test files peak at: `Test/G0SubChecks.lean`
      43 s, 4.2 GB (5.1 GB in the gate's container); `Test/G0SubSource.lean` and
      `Test/G0SubAnswer.lean` 2 s, 3.3 GB.
  - **The README section** covers both entry points and includes R6's sentence. **ADR 0009's S5
    had promised a README section that was never written**, so this one covers ADR 0009 too.

## Follow-ups

- **F1, R-exp-1096 (recorded 2026-11-09, lead's decision 5 on the stage 2 scoping; not
  changed).** `exp(4x)/√(exp(8x)+16)` is genus 0 with `θ₀ = e^{4x}`
  (`∫ dθ/(4√(θ² + 16))`), but the front end refuses it: `choose_theta0`
  (`scripts/g0q_sub_frontend.py`) takes `q = 1/lcm` of the denominators of the `r` in every
  `exp(r·x)`, here `q = 1` (`θ₀ = eˣ`), so the radicand is `θ₀⁸ + 16` and the entry is refused with
  "squarefree part of degree 8 (genus > 0)" (run 2026-11-09). Taking `q` as the gcd of the `r`
  (here 4) would translate it. The change is untrusted front-end code (rule 3 still checks the
  translation), but it changes which corpus entries are answered: one more entry, with the
  rule-14 record. Found by `v2-stage2-scope.md` §2.3.
- **F2, Rubi's algebraic genus-0 entries (recorded 2026-11-09, the lead's answer 3 on ADR 0011
  draft v1; covers ADR 0009's class as well).** The triage of Rubi's 40 algebraic files
  (`sources/rubi-algebraic/`, `notes/research/adr11-rubi-alg-triage.py`; ADR 0011 "Corpus
  impact") finds **1,272** parameter-free entries with one quadratic radical of genus 0 (radicand
  of squarefree degree ≤ 2), all with an elementary antiderivative in Rubi. They are G0-Q's
  (ADR 0009) bottom-level class, not in `corpus/`. Not yet translated or run: a corpus follow-up
  (front end, rule-3 cross-check, rule-14 record), not part of ADR 0011.
  **Done (2026-11-10, the lead's decision on the F2 triage):** `scripts/run_g0qrubialg.py`
  runs them all through ADR 0009's front end. **1,114 answered `integral`**, as Rubi; 0
  differences. **158 refused**: 152 conics with no rational point (27 with no real point; all
  checked by SymPy's `diop_ternary_quadratic`; they need number-field constants) and 6 with two
  radicands (rule 1). Lean: `Test/G0RubiAlg1–10.lean` (about 120 guards each; 4.8–48.3 s,
  at most 3.52 GB per file). Results: `corpus/G0Q_RUBIALG_RESULTS.md`,
  `corpus/g0q_rubialg_results.json`.
- **F3, `integral`'s meaning at height 0 (recorded 2026-11-10, the lead, from the review of ADR
  0012 draft v1, finding H-1; covers ADR 0009 as well).** `SubResult.Holds` (and ADR 0009's
  `G0Result.Holds`) define `.integral ⇒ HasElementaryIntegral L (R.srcVal inp.src.f)`. Where the
  realization field is `C(s)` with `s′ ∈ C(s)` (ADR 0009 at `m = 0`), every element has an
  elementary integral, so that meaning holds whatever the run checked. Proposed: strengthen it to
  the certificate's identity read through the realization, with `HasElementaryIntegral` as a
  corollary, as ADR 0012 draft v2 does (its E9, "Follow-ups" F1). Not yet checked: which of this
  ADR's inputs reach such a field. Changing a signed-off meaning needs the lead's sign-off.

## Amendment F3: `integral` states the certificate's identity (signed off 2026-11-10, built)

Status: **Signed off (lead, 2026-11-10) as draft v3: v2 (`730a031`) with the review's L-1, L-2,
L-3, N-1, N-2** (`notes/reviews/2026-11-10-f3.md`). The only statement change after the review is
L-3 (E7's `integral` and `notElementary` clauses gain `inp.src.hasGen = false`, as E9). **Built**
(build log at the end of this section). The quantifier question is settled: the per-realization
form stays, and ADR 0014 quantifies over F3's predicate. It answers this
ADR's follow-up F3 (recorded at `8fa8e7e`, on `main` since `88eb056`), which covers ADR 0009 as
well (ADR 0009 points here), and, by the lead's answer (c), ADR 0011's follow-up F1 (ADR 0011
points here). Lean text: Appendix F3-A below (`~/scratch/f3/Draft.lean`, verbatim).
Everything marked *our reading* is this session's interpretation.

**The lead's answers to v1's questions (2026-11-10):** (a) one amendment for ADRs 0009 and 0010;
(b) D6/E6 changed in place, with `HasElementaryIntegral` kept as the corollaries G3′/J3s′; (c)
ADR 0011's F1 folded in: E7's `integral` states its antiderivative, H8's meaning strengthened,
`HasElementaryIntegral` as a corollary (H8′). Draft v2 does all three.

**The quantifier question (settled, the lead, 2026-11-10).** ADR 0014's re-review considered
whether these meanings should use two quantifiers (a realization exists, and the identity holds in
every one). Settled: F3 keeps its **per-realization form**, as drafted; ADR 0014 will quantify
over F3's predicate (a reviewer has machine-checked that link). Existence stays a separate
signed-off statement in each ADR (ADR 0009's G5 `exists_origRealization`, ADR 0010's J5
`exists_subRealization`, ADR 0011's H10 `exists_hypRealization`).

### Why

- ADR 0009's D6 (`G0Result.Holds`) and this ADR's E6 (`SubResult.Holds`) give `integral` the
  meaning `HasElementaryIntegral L (R.srcVal inp.src.f)`.
- Where the realization field is `C(s)` with `s′ ∈ C(s)`, every element has an elementary integral
  (partial fractions over an algebraically closed `C`). ADR 0009 at `m = 0` is such a case
  (`gen` gives `L = C(ρ t)`), so there the meaning holds **whatever the run checked**: a run that
  skipped `checkSrc`, or solved the wrong transformed integrand, still satisfies G3 (ADR 0012 review
  H-1, the same vacuity at height 0).
- Which of this ADR's inputs reach such a field was not checked (F3). The amendment makes the
  question moot: the new meaning is not vacuous on any input.
- ADR 0011's E7 is not vacuous (stage 2a has `notElementary` answers on the same curves), but it
  does not read its certificate; ADR 0013's F5 now does (its G9), and F1 asks for the same here.

### The change

| # | name | change |
|---|---|---|
| A1 (new) | `certVal C ψ ic` | v1's certificate read along an embedding `ψ : Lvl n →+* L`, with `L`'s derivation: `(ψ v)′ + Σ cᵢ·logDeriv(ψ uᵢ) + Σ_{rs} Σ_{R(α)=0} α·logDeriv(S_ψ(α))` (roots in `C`, distinct, decided classically) |
| D6 (ADR 0009, amended) | `G0Result.Holds` | `.answer _ _ _ (.integral ic _)` ⇒ `R.srcVal inp.src.f = certVal C R.ρ ic`; the other clauses unchanged |
| E6 (ADR 0010, amended) | `SubResult.Holds` | the same, with `SubRealization` |
| G3, J3s | `rischG0_sound`, `rischSub_sound` | **text unchanged**; they now state the identity |
| G3′, J3s′ (new) | `rischG0_hasElementaryIntegral`, `rischSub_hasElementaryIntegral` | the corollary: an `integral` answer gives `HasElementaryIntegral L (R.srcVal f)` (v1's meaning) |
| A2 (new; ADR 0011) | `LinWit.solVal` | a linear-system witness's solution `b` (`0` for an inconsistency vector) |
| E7 (ADR 0011, amended) | `HypResult.Holds` | `.integral c ..` ⇒ `inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev c.lin.solVal)·R.y)′`; `.notElementary ..` ⇒ `inp.src.hasGen = false ∧` E7's meaning (v3, review L-3: `srcVal` reads generators as `0`, as E9's; `checkSrcH` already excludes them, `checkSrcH_hasGen`); refusals unchanged |
| H8 | `rischHyp_sound` | **text unchanged**; it now states the identity |
| H8′ (new) | `rischHyp_hasElementaryIntegral` | the corollary (through H4 for the even part) |

- **Only the `integral` clause changes.** `notElementary`, `invalidTower`, `unknown` and refusals
  keep their meanings; no definition the runs compute (D1–D5, D7; E1–E4) changes.
- **The form follows the v1 checker.** `checkTowerIntegral` checks
  `g = D v + Σ cᵢ·D uᵢ/uᵢ + Σ contrib(rs)` at the stored level, `g = f·X′(t)`, `D = d/dt`.
  Read through `ρ` with `L`'s derivation (`d/dx = (1/X′)·d/dt`), this is
  `srcVal f = (ρ v)′ + Σ cᵢ·logDeriv(ρ uᵢ) + Σ α·logDeriv(S(α))`: the antiderivative the user
  sees, in `x` and `y`.
- **ADR 0011.** H8's proof already derives `ev B·y = ((ev h + ev b)·y)′`; the amended E7 states
  it on the source (with `srcVal_eq`). `A` is left as it is: its elementary integral comes from H4,
  not from the certificate, so H8′ uses H4.
- **ADR 0013** reads stage 2a's meaning through `HypBResult.Holds (.stage2a r) = r.Holds R`, so its
  G3 inherits the stronger meaning with no text change; its proofs use `rischHyp_sound` by name and
  its own `stage2a_integral_sound`, so *our reading* is that they need only re-elaboration.
- **In the draft** the amended meanings are `HoldsF3` beside the library's `Holds`, so it compiles;
  the amendment replaces the bodies.

### Proofs (in the draft; Appendix F3-A)

- **G3, `integral` case.** `toRealization` (G4a) is a v1 realization in `Scaled L w`, `w = ρ(X′)`.
  `checkTowerIntegral_sound_gen` with `ψ = (R.toRealization hc hs).ρ` gives v1's identity in
  `Scaled L w`; its left side is `of (w·srcVal f)` (`toRealization_gOf`). Take `.val`:
  `Scaled.deriv_of`, `Scaled.logDeriv_of` and `algebraMap C (Scaled L w) = of ∘ algebraMap C L`
  turn every term into `w` times its `L` counterpart; cancel `w ≠ 0` (`w_ne_zero`). The other
  cases are G3's proof unchanged. J3s: the same with `toRealization_gOfS`. About 50 lines each
  (`integral_identity`, `integral_identityS`).
- **G3′, J3s′.** G3 (resp. J3s) for the answer; `certVal` is a Liouville form (`ρ` of rationals
  and `C`'s roots are constants: `R.const`, `derivation_ratCast`);
  `hasElementaryIntegral_of_liouville` (through ADR 0011's `HasLF`). About 40 lines shared
  (`hasLF_certVal`).
- **H8, H8′.** H8's `integral` case: `srcVal_eq`, `deriv_b_y`, `sub_deriv_eq_cr` (its own proof's
  steps); the other cases are H8's. H8′ from H8: `ev B·y = ((ev h + ev b)·y)′`, then H4 and
  `hasElementaryIntegral_of_eq_deriv`. About 30 lines.
- **Callers.** `Risch/G0/Exists.lean:134` and `Risch/G0/Sub/Exists.lean:164` use G3/J3s only
  through `Holds`; *our reading* is that they need no change beyond re-elaboration. `Test/G0Answer.lean`
  and `Test/G0SubAnswer.lean` restate G3/J3s by name (`@rischG0_sound`), so they keep compiling;
  the corollaries get new rows there.

### Statement-level controls (machine-checked by the review: `~/scratch/review-f3/w/W0–W3.lean`)

With the amended meaning, each of these mutants of the signed-off code makes G3 (resp. J3s) false,
while v1's meaning stays true on the same inputs:
- `checkSrc`'s integrand clause dropped (`toT c m f = some f`): the stored `f` need not be the
  source, and `srcVal f ≠ certVal` for a wrong `f`;
- `gOf` without the factor `X′(t)`: the run certifies `f dt` instead of `f dx`;
- `checkParam`'s coordinate clause dropped (`evalCoord coord X Y = t`): `ρ(t)` is not `t(x, y)`;
- (d) a control on **the integrator and the checker together** (v3, review L-1): a wrong certificate
  from the integrator (log coefficients doubled) with a checker that accepts it (halved) makes G3
  false. A checker-only mutant is equivalent at the statement level, since the run's own
  certificate always passes (`runUW_int_check`); a stricter checker only turns answers into
  `unknown`, which the corpus guards catch.
- (ADR 0011) `checkLin`'s `sol` identity weakened (e.g. `Lop P b = c_r` for `2·c_r`), or the Hermite
  part's derivative `h′ + h·P′/(2P)` mis-computed: H8 (amended) is false for the accepted `h`, `b`,
  where v1's meaning need not be (an elementary integrand certified by a wrong antiderivative).

The review confirmed each with a concrete witness in a realization over `AlgebraicClosure ℚ`
(standard axioms), for G0, G0.Sub and Hyp (its table, item 1). (v3, L-3) The `gen` mutant of
`toH` (`gen ↦ some 0`) now makes H8 false too: E7's new conjunct `src.hasGen = false` fails.

### Checklist (CLAUDE.md), run on draft v3

1. **Rule 9c.** No new input. `certVal` reads only the answer's v1 certificate (a witness, checked
   by `checkTowerIntegral`) and the realization's `ρ`; `solVal` only the answer's stage-2a
   witness.
2. **Degenerate settings.** `m = 0` (the vacuous case): the new meaning is an identity, true only
   for the certified antiderivative. Empty `logs` and `roots`; `v = 0` with `f = 0`
   (`srcVal 0 = 0 = certVal`). A log argument `uᵢ = 0` is excluded by `checkTowerIntegral`
   (`cu.2 ≠ 0`); a root sum with no roots in `C` contributes `0` on both sides. Characteristic `p`
   and the zero derivation are out, as in ADRs 0009/0010. No `#guard` can test a `Prop`; the
   existing corpus guards (`Test/G0Corpus.lean`, `Test/G0SubCorpus.lean`, `Test/G0RubiAlg*.lean`)
   are unaffected, since no computed definition changes.
3. **Honest-input controls.** No new reject exit.
4. **No unstated signatures.** `certVal` (A1) is used by D6 and E6 only, `solVal` (A2) by E7 only;
   G3, J3s, H8 and their corollaries state them. `toH_hasGen`/`checkSrcH_hasGen` (v3) serve H8.
5. **Path coverage.** The runs are unchanged; every `integral` answer now carries the identity.
6. **Stand-ins.** None.
7. **Failure-site table** (`check_failure_sites.py` output below).

**Commands run (2026-11-10).** Draft v2: `lake env lean ~/scratch/f3/Draft.lean` (worktree at
`91f468d`): 0 errors, 0 warnings, 2.0 s, 3.40 GB; the six theorems' `#print axioms` as above;
unchanged on `05241a3` and (the review) `89f8271`. Draft v3 (L-3): compiles on `main` at
`4e4a8cd`, 0 errors, 0 warnings. The failure-site check now runs against the built
library (L-2): the table names the library theorems, and `--draft` is the three amended files
concatenated (below).

**Build (v3, as built; review L-2).**
- **`certVal` (A1) is in `Risch/G0/Defs.lean`**, beside D6 (after `OrigRealization.w`); E6 reads it
  from there. `integral_identity(S)`, `hasLF_certVal` and G3′/J3s′ are in `Risch/G0/Answer.lean`
  and `Risch/G0/Sub/Answer.lean`.
- **New import edges:** `Risch/G0/Answer.lean` imports `Risch.Hyp.Split` (for `HasLF`; no cycle:
  `Risch.Hyp.Split` reaches only `G0.Defs`, `G0.Param`, `G0.Scaled`, `G0.Subst`); (L-3)
  `Risch/Hyp/Defs.lean` imports `Risch.G0K.Defs` (for `XYExpr.hasGen`; no cycle, `G0K` imports no
  `Hyp` file).
- **ADR 0011:** `solVal` (A2) and E7's clauses in `Risch/Hyp/Defs.lean`; H8's cases,
  `toH_hasGen`, `checkSrcH_hasGen` and H8′ in `Risch/Hyp/Sound.lean`.
- **Tests:** G3′ in `Test/G0Answer.lean`, J3s′ in `Test/G0SubAnswer.lean`, H8′ in
  `Test/HypSignedOff.lean`.
- **Lemma map:** H8′ added to RISCH-116; new row RISCH-124 (F3: G3, G3′, J3s, J3s′, H8, H8′).
- **README:** the G0/G0.Sub and stage-2a paragraphs say that an `integral` answer means the printed
  antiderivative.
- The reviewer's `trial.patch` was applied first, then L-3 on top. No other file needed a change
  (ADR 0013's `LogSound.lean` and ADR 0012's `G0K` re-elaborate).
- **Checks** (2026-11-10, on `main` at `cbba3b6` merged in): `lake build Risch` (3119 jobs) ok;
  axiom audit passed (8649 declarations); import check passed (285 files); lemma-map check passed
  (181 proved rows, 159 signed-off statements); `Test/G0Answer.lean` 1.89 s, 3.41 GB;
  `Test/G0SubAnswer.lean` 1.89 s, 3.42 GB; `Test/HypSignedOff.lean` 2.00 s, 3.42 GB (under the
  gate lock); `Test/HypChecks.lean`, `Test/HypLogChecks.lean`, `Test/G0KSignedOff.lean` pass.
  Changed in the library: 239 insertions and 14 deletions in 6 files (estimate 200–400).

### F3 failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the stored integrand is not the source, the run still answering | an `integral` about another integrand that G3 accepts at `m = 0` | `rischG0_sound`, `rischSub_sound` |
| the transformed integrand computed wrongly (`X′` factor) | an antiderivative of `f dt` reported for `f dx` | `rischG0_sound`, `rischSub_sound` |
| the coordinate `t(x, y)` not checked | a certificate for another field | `rischG0_sound`, `rischSub_sound` |
| v1's identity read with the wrong derivation (`d/dt` for `d/dx`) | an identity in the wrong field | `rischG0_sound`, `rischSub_sound` |
| `HasElementaryIntegral` lost by the change | a weaker headline than v1's | `rischG0_hasElementaryIntegral`, `rischSub_hasElementaryIntegral` |
| (ADR 0011) stage 2a's `integral` not tied to its witnesses `h`, `b` | an `integral` certified by a wrong antiderivative | `rischHyp_sound` |
| (ADR 0011) `HasElementaryIntegral` lost (the even part) | a weaker headline than E7's | `rischHyp_hasElementaryIntegral` |
| (ADR 0011, v3: L-3) a source with generators accepted, read as `0` | an `integral` about `0` | `rischHyp_sound`, `checkSrcH_hasGen` |

```
ok   row the stored integrand is not the source, the run still answering: rischG0_sound, rischSub_sound
ok   row the transformed integrand computed wrongly (`X′` factor): rischG0_sound, rischSub_sound
ok   row the coordinate `t(x, y)` not checked: rischG0_sound, rischSub_sound
ok   row v1's identity read with the wrong derivation (`d/dt` for `d/dx`): rischG0_sound, rischSub_sound
ok   row `HasElementaryIntegral` lost by the change: rischG0_hasElementaryIntegral, rischSub_hasElementaryIntegral
ok   row (ADR 0011) stage 2a's `integral` not tied to its witnesses `h`, `b`: rischHyp_sound
ok   row (ADR 0011) `HasElementaryIntegral` lost (the even part): rischHyp_hasElementaryIntegral
ok   row (ADR 0011, v3: L-3) a source with generators accepted, read as `0`: rischHyp_sound, checkSrcH_hasGen
failure-site check passed (8 rows, draft /home/claude/scratch/f3/lib-concat.lean)
exit=0
```

(`--draft ~/scratch/f3/lib-concat.lean`: `Risch/G0/Answer.lean`, `Risch/G0/Sub/Answer.lean` and
`Risch/Hyp/Sound.lean` concatenated, as built. The check verifies names only; the review's
witnesses verify that the statements exclude rows 1–3, 6 and 8.)

### Questions for the lead (v1's; answered)

1. **One amendment for both ADRs** (proposed), or two separate ones? The change is the same
   clause in both, and ADR 0012's E9 already has this form.
2. **Separate statements or in place?** The draft proposes changing D6/E6 in place (G3/J3s keep
   their text and get stronger). The alternative keeps D6/E6 and adds new theorems with the
   identity, leaving the vacuous meaning in place.
3. ~~ADR 0011's F1~~: answered (c), folded in.

Answered: 1 (a), 2 (b), 3 (c), above; the quantifier question settled (per-realization form).

## Context

ADR 0009 (G0-Q) answers integrands in a genus-0 radical `yⁿ = a(x)`, `a ∈ ℚ(x)`, with an exp/log
tower above. It refuses a radical above an exp/log step. 25 of those entries in
`corpus/explog_excluded.json` have a single radical whose radicand is a rational function of
**one** first step `θ₀`, with `θ₀ = e^{qx}` (15 entries) or `θ₀ = log x` (10 entries), of genus 0
with a ℚ-point:

| | entries now excluded that G0-Q would answer |
|---|---|
| ADR 0009 (bottom-level radical) | **24**, all answered (S5, `corpus/G0Q_RESULTS.md`) |
| with this ADR | **49** = 24 + 25 (15 after `θ₀ = e^{qx}`, 10 after `θ₀ = log x`) |

**The mathematics.** Let `θ₀ = e^{qx}`. Then `ℚ(θ₀, y) = ℚ(t)` by a checked parametrization
`θ₀ = X(t)`, `y = Y(t)` (ADR 0009's certificate, unchanged), and `x` is a logarithm over it:
`q·x = log X(t)`. Likewise for `θ₀ = log x`, `x = exp X(t)`. So the user's field
`ℚ(x, θ₀, y, θ₁, …)` **is** a v1 tower over `ℚ(t)`:
- `ℚ(t)`, then
- `x`'s step, inverted: `z = log X(t)` (with `x = z/q`), or `z = exp X(t)` (with `x = z`), then
- the source's further steps, in `t`.

Its derivation has `x′ = 1`, not `t′ = 1`. Scaling by `w` makes `t′ = 1`:

| `θ₀` | `θ₀′` | `t′` (from `θ₀ = X(t)`) | `w = 1/t′` | `z` under `w·D` |
|---|---|---|---|---|
| `e^{qx}` | `q·θ₀` | `q·X/X′` | `X′(t)/(q·X(t))` | `(q·x)′·w = X′/X = (log X)′` ✓ |
| `log x` | `1/x` | `1/(x·X′)` | `x·X′(t) = z·X′(t)` | `x′·w = z·X′ = (exp X)′`-relation ✓ |

ADR 0009's G2 (`hasElementaryIntegral_scale_iff`, proved) moves the answer across the scaling.
So the problem `(T, f·w)` goes to v1's `risch` unchanged, exactly as in ADR 0009, where the scale
factor was `X′(t)`. The proofs are ADR 0009's proofs with one more generator (`z`) and a
different scale factor.

**What ADR 0009 sketched instead (route A).** For an `x`-free integrand `f ∈ ℚ(θ₀, y)`, prove
that `f` has an elementary integral over `ℚ(x, θ₀, y)` iff it has one over `ℚ(θ₀, y)` with
`d/dθ₀` (Liouville and its converse; the field `ℚ(x, θ₀, y)` is a log or exp extension of
`ℚ(θ₀, y)`). Then call G0-Q on `f/(qθ₀)` or `x·f`. Comparison under "Decisions proposed".

## Scope

- **In:**
  - one substituted first step `θ₀ = exp(q·x)` (`q ∈ ℚ`, `q ≠ 0`) or `θ₀ = log x`, with one
    radical `yⁿ = a(θ₀)`, `a ∈ ℚ(θ₀)`, of genus 0 with a parametrization over ℚ;
  - further exp/log steps above, and `x` anywhere in the integrand and the step arguments;
  - the input, the source check, the scale factor, the run and the meaning (E1–E6);
  - statements J1–J10;
  - the front end's extension (S4) and the corpus run of the 25 entries (S5).
- **Out:**
  - a radical over two first steps (`√(x + eˣ)`: 13 corpus entries) or over `e^{x²}` (2): `x` is
    then not a step over `ℚ(θ₀, y)`;
  - several radicals, genus > 0, conics with no ℚ-point (as in ADR 0009);
  - `θ₀ = e^{qx + c}` or `log(c·x)` with a constant `c`: refused by the check (a test); the
    refusal is conservative (Decision 1);
  - checked rewrites of step arguments (ADR 0008's territory), including `e^{2x} ↦ θ₀²` in Lean:
    here a front-end rule (2′), cross-checked by ADR 0009's rule 3 as signed off (Decision 4);
  - route A's descent lemma (unless the lead chooses it);
  - any change to `risch` or to ADR 0009's signed-off definitions and statements.

## Decisions proposed

1. **Route B: `x` is stored as the first v1 step over `ℚ(t)`, inverted.** The input (E1) is
   ADR 0009's input with one more field, the substitution's kind (`exp q` or `log`), and two
   readings changed:
   - the radicand `a` and the coordinate are in `u = θ₀` (`Lvl 0`'s variable read as `θ₀`);
   - the source's `gen 0` is `θ₀`, and its step 0 is `θ₀`'s step (`exp(q·x)` or `log x`).

   The source check (E3) differs from ADR 0009's `checkSrc` only at step 0:
   - the source step 0 has the substitution's kind, and its argument written in `t` **is `z`**
     (with `x ↦ z/q` or `x ↦ z`), so the argument is `q·x` or `x` in value;
   - the stored step 0 has the **inverted** kind and argument **exactly `X(t)`**.

   Steps `i ≥ 1` and the integrand are checked as in ADR 0009 (no rewriting). A constant in
   either step 0 (`log(2·X(t))`, `e^{x+1}`, `log(2x)`) fails the check (tests). **The rejection
   is conservative, not needed for soundness** (review R4):
   - `log(2·X(t))` stored has the same `T.D` as `log X(t)`, and `e^{x+1}` gives `θ₀′ = θ₀`, as
     `eˣ` does. Realizations see only derivatives, and `x_img` pins `ρ z = q·x` exactly, so
     accepting these inputs would leave J4a, J4 and J3s true.
   - Rejecting them keeps J3's exact form (`ρ z = srcVal arg`) and the stored problem literally
     the source.
   - In general: an additive constant in a step argument cannot change an answer; a relation
     between steps is caught by v1's regularity check on `T.D` (`invalidTower`); a non-rational
     constant in the user's input (`e^{x+1}` next to `eˣ`) is refused by the front end or ends as
     `invalidTower` (the review's probes (c)–(e)).
2. **The certificate is ADR 0009's, unchanged** (`ParamCert`, `checkParam`, G1b, G8), applied to
   `yⁿ = a(u)`. `checkParamS` is `checkParam` on the input's projection `toG0`.
3. **The meaning (E5, E6) is stated in `x`, `θ₀`, `y`:** a realization has `x′ = 1`, `yⁿ = a(θ₀)`,
   each source generator (`θ₀` included) satisfying its source step's equation, and an embedding
   `ρ` of the stored levels with `t ↦ coord(θ₀, y)` and **`ρ(xImg) = x`** (`x_img`). `x_img` is a
   link like ADR 0009's `coord`, not a derivative statement; it fixes the constant of integration
   of `z` to the one the user's `x` has.
4. **Front-end rule 2′ (new; untrusted): the one exception to ADR 0009's rule 2.** ADR 0009's
   rule 2 writes every step argument and the integrand literally ("never rewrite a step's
   argument"). Rule 2′ is the only rewrite allowed, and nothing else is rewritten: in the
   source's integrand, in **every step argument**, and in the radicand `a(θ₀)`, `exp(r·x)` with
   `r/q ∈ ℤ` is written `θ₀^{r/q}`, and `log x` (log case) is written `θ₀`. This is the identity
   `exp(k·A) = exp(A)^k` on all of ℂ (no branch), and `θ₀ = log x` by definition.
   - **Rule 3 is ADR 0009's, as signed off** (`g0q_frontend.crosscheck`: 12 seeded points, 4 on
     `x > 0`, 4 on `x < 0`, 4 complex; at least 8 usable), **extended with `θ₀`**. It compares
     the integrand and each step argument `i ≥ 1`, as rewritten by rule 2′, with their SymPy
     originals, and evaluates the source's steps from the source's own arguments.
   - **The step-0 evaluation rule.** Step 0 (`θ₀`) can have no SymPy original (`q = 1/k` makes
     `e^{x/k}` up). Rule 3 evaluates it as the principal `exp(q·x)` or `log x` and does not
     compare its argument; Lean checks that argument instead (`checkSrcS`: it is `z` in value).
   - A correct rule-2′ rewrite never trips rule 3, since the identity holds everywhere; a wrong
     power changes values everywhere. The residual risk is the numerically invisible error that
     rule 3 already accepts for ADR 0009 (lead, 2026-11-09, answer 2).

   **The alternative,** storing `e^{2x}` as its own step, gives an irregular tower
   (`e^{2x} = θ₀²`), so v1 answers `invalidTower`. Checked rewrites in Lean are ADR 0008's
   territory.
5. **A separate entry point `rischSubWith`**, next to `rischG0With`. ADR 0009's definitions and
   proofs are not changed. Which entry point to call is the front end's choice (it already is:
   refusals and answers are per entry point).

**Route A versus route B** (both reach the same 25 entries: `~/scratch/adr10/triage_routes.py`,
Appendix C):

| | route A (descent lemma, ADR 0009's sketch) | **route B (this draft)** |
|---|---|---|
| new mathematics | a descent lemma: `F = E(z)` elementary over `E`, `g ∈ E`: `HasElementaryIntegral F g ↔ HasElementaryIntegral E g` (with `ContainConstants`), and `HasElementaryIntegralAnyConstants F g → … E g`; via `Risch.liouville`, `hasElementaryIntegral_of_liouville`, and composing `ElementaryTower`s | none: G2, G1's algebra (`IsParam.realize`), `deriv_of_steps` / `steps_of_deriv`, `Risch.deriv_eq_of_adjoin` (all proved, ADR 0009) |
| new infrastructure | `E = ℚ(θ₀, y, …)` as a differential **subfield** of the realization with a scaled, restricted derivation (an `IntermediateField` with its own `Differential` instance: a sign-off item), and a G0-Q realization inside it | one more generator in ADR 0009's realization transfer |
| integrands | exp case: `x`-free only (`f ∈ ℚ(θ₀, y, …)`); a check that `x` does not occur | `x` anywhere: `x` is a tower element |
| `log x` case | **route B's log case**, with `x`-freeness checked: `dx = x·dθ₀` and `x = e^{θ₀}`, so `x·f` contains `x`, and the tower needs the exp step `e^{θ₀}`, i.e. route B's exp tower. No descent lemma is involved (`x·f ∉ ℚ(θ₀, y)`) | the stored tower has an exp step (`x = exp X(t)`): v1's "never `unknown`" (J6, J10) does not cover it; all 10 corpus entries answer (prototype run) |
| estimate | 600–1,800 Lean lines for the exp case (lemma 150–400, subfield and glue 400–1,400), plus route B's log case | 900–2,400 (mostly mirrors of ADR 0009's S2b, S4) |
| corpus | 25 | 25 (same entries); also e.g. `∫ (y + x·eˣ/(2y))` with `y² = 1 + eˣ` (a test) |

So "never `unknown`" does not separate the routes in the log case: route A's lemma, and its
restriction to `x`-free integrands, matter only in the exp case (review R3; ADR 0009's sketch spoke
only of the exp case).

**Recommendation: route B** (chosen by the lead, 2026-11-09). It reuses proved, signed-off machinery, needs no `Differential`
instance on a subfield, and covers more integrands. Route A's lemma is mathematically natural
and would be reusable for other descents; it is not needed for these entries.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| E1 | `SubKind` (`exp q`, `log`), `SubKind.srcKind`, `SubKind.storedKind`, `SubInput`, `SubInput.toG0` | the problem: radical in `θ₀`, coordinate, substitution kind, source, stored tower and integrand | the problem a headline speaks about |
| E2 | `checkParamS` | ADR 0009's `checkParam` on `toG0` | a checker (reuses D3) |
| E3 | `zTop`, `xImg`, `toTS`, `SubKind.ok`, `stepOK`, `checkSrcS`, `wS`, `gOfS` | the source written in `t` (`x ↦ z/q` or `z`; `gen 0 ↦ X(t)`), the source check with step 0 inverted, the scale factor `w` and the transformed integrand | a checker; it carries decision 1's guarantee; `wS` is the derivation change |
| E4 | `SubResult`, `rischSubCore`, `rischSubWith` | the answer type and the run; ADR 0009's `RefuseReason`, unchanged | the answer type of a headline |
| E5 | `SubRealization`, `srcGen`, `SubRealization.srcVal`, `SubRealization.w` | `ρ`, `ev`, `x`, `y`; `x_deriv`, `x_img`, `rad`, `coord`, `steps` (source equations, `θ₀` included), `const`, `constants`, `gen` | the meaning of the problem |
| E6 | `SubResult.Holds` | as ADR 0009's D6, about the source integrand in `x`, `θ₀`, `y` | the meaning of answers |

Reused unchanged from ADR 0009 (signed off): `XYExpr`, `StepKind`, `SrcStep`, `Source`,
`XYExpr.eval`, `ParamCert`, `checkParam` and its helpers, `argsTop`, `genAt`, `from0`, `genVal`,
`RefuseReason`, `Scaled`.

**Sanity tests** (Appendix B):
- **E3:** `gOfS` is `Y·X′` for R-exp-1084 (`w = X′/X` cancels `θ₀`), and `2t²` for R-log-270
  (`w = z·X′` cancels the `1/x`); every path input passes `checkSrcS`; `q = 1/2`
  (`x ↦ 2z`) passes; `q = 2` with source `exp(2x)` passes and with `q = 1` fails.
- **E5:** non-vacuity is J5, a statement.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | ADR 0009 analogue |
|---|---|---|---|
| J1 | `checkParamS_sound` | a checked certificate gives, in every realization, `θ₀ = X(t)`, `y = Y(t)`, and `X′(t)·t′ = θ₀′` | G1 |
| J2 | `toTS_sound` | **the meaning lemma:** `ρ(toTS e) = ⟦e⟧(x, y, θ)` in every realization | G11 |
| J3 | `checkSrcS_sound` | with both checks: `ρ f` is the source integrand; source step 0 has the substitution's kind and `ρ z` is its argument's value; stored step 0 is the inverted kind with argument `X(t)`; every later stored step is its source step | G12 |
| J4a | `SubRealization.w_ne_zero`, `SubRealization.toRealization`, `toRealization_ρ` | with both checks, `w ≠ 0` and a realization is a v1 realization of `T` in `Scaled L w`, with the same embedding | G4a, G4a′ |
| **J4** | `rischSub_answer_iff` | **the answer correspondence:** the source integrand has an elementary integral iff `f·w` does in the transformed realization; with and without new constants | G4 |
| J3s | `rischSub_sound` | every answer holds in every realization, for every producer | G3 |
| J3b | `rischSub_unknown_sound` | `unknown` citing questions none of which holds: not elementary | G3b |
| J5 | `exists_subRealization` | non-vacuity: both checks and a regular tower give realizations over every algebraically closed `C` of characteristic 0 | G5 |
| J6 | `rischSub_ne_internal` | never `notYetImplemented` or `internalError`; never `unknown` on a log tower | G6 |
| J7 | `rischSubCore_answer` | pass-through, for every solver | G7 |
| J8 | `checkParamS_unique` | two checked certificates are equal (G8 on `toG0`) | G8 |
| J9 | `rischSub_refused_iff` | the three refusals, exactly | G9 |
| J10 | `rischSub_correct_logTower` | log towers (the `exp(q·x)` substitution with log steps above), combined: realizations exist, answers hold, never `unknown` | G10 |

G1b (`checkParam_irreducible`) and G2 (`hasElementaryIntegral_scale_iff`) are used as proved.

**Proof sketches** (*our reading*):
- **J1** (S1). The algebraic part is `IsParam.realize` (proved, derivative-free) with `ev`, `ρ`
  on level 0. The derivative part: `ρ ∘ from0` and `D` give a derivation of `ℚ(t)` into `L`,
  determined by its value at `t` (chain rule), so `(ρ X(t))′ = ρ(X′(t))·(ρ t)′`, and
  `ρ X(t) = θ₀` by the first part.
- **J2** (S1). Induction on the expression, as `toT_eval`: `x` by `x_img`, `y` and `gen 0` by J1,
  `gen (i+1)` by `genVal`.
- **J3** (S1). As `checkSrc_sound`, with index 0 split off (`all_zip_zipIdx`, `argsTop_length`).
- **J4a** (S2). `w ≠ 0`: `X′ ≠ 0` (degree check), `X ≠ 0`, `q ≠ 0` (`SubKind.ok`), `z ≠ 0`. The
  derivations `w·D` and `T.D` (through `ρ`) agree on the generators of `Lvl m`:
  - on `t`: `w·t′ = 1` by J1 and source step 0 (`θ₀′ = q·θ₀`, or `θ₀′ = 1/x`, since step 0's
    argument evaluates to `ρ z = q·x` or `x` by J3 and `x_img`);
  - on `z`: `w·(q·x)′ = X′/X = ρ(T.D z)` (log step `log X(t)`), or `w·x′ = z·X′ = ρ(T.D z)` (exp
    step `exp X(t)`);
  - on `θ_{i ≥ 1}`: `steps` and J3 with the chain rule (`StepHolds.scale`, `deriv_of_steps`).

  Then `Risch.deriv_eq_of_adjoin` with `Lvl.adjoin_gens`. Constants, `gen`: `Scaled.constants_of`,
  `Scaled.gen_of`.
- **J4** is J3 and G2 on `ρ f`. **J3s, J3b, J6, J10** are `risch_sound`, `risch_unknown_sound`,
  `risch_ne_internal`, `risch_ne_unknown_of_logTower` in `toRealization`, transported by J4.
  **J7, J9** follow from the definition; **J8** is G8.
- **J5** (S3). v1's realization `ρ′` of `T` in `L′` (`exists_realization`, needs `hreg`). Set
  `L := Scaled L′ (ρ′ w)⁻¹`, `x := ρ′(xImg)`, `y := ρ′(Y(t))`, `ev := ρ′ ∘ from0 ∘ substHom X`
  (`u ↦ X(t)`). Then `x′ = (ρ′ w)⁻¹·ρ′(T.D xImg) = 1` (the table in "Context"); `θ₀`'s equation
  likewise; `rad`, `coord` from `checkParam`; steps `i ≥ 1` by `steps_of_deriv` and J3.

## Corpus impact

From `~/scratch/adr10/triage_routes.py` (untrusted, Appendix C) on `corpus/explog_excluded.json`
(124 entries; 46 with a radical above an exp/log step):

| | entries |
|---|---|
| answered by ADR 0009 | 24 |
| **added by this ADR** (one radical over `θ₀ = e^{qx}` or `log x`, genus 0, ℚ-point found) | **25**: 15 exp (13 with `n = 2`, R-exp-1140 with `n = 3`, R-exp-1141 with `n = 4`), 10 log (`n = 2`) |
| **total** | **49** (ADR 0009's "with the substitution" count, now by entry) |
| radical above exp/log, not reached | 21: 13 radicands mixing `x` and `eˣ` (`√(x + eˣ)`, `(x + eˣ)^{1/3}`, `√(x³ + 5eˣ)`); 2 over `e^{x²}`; 2 conics with no ℚ-point found (R-exp-1051, 1142); 1 genus 3 (R-exp-1096; its integrand lies in a genus-0 subfield) |

- Every exp entry has `q = 1` (`exp(r·x)` with `r ∈ ℤ` only). `q ≠ 1` is tested synthetically
  (`q = 1/2`, `q = 2`).
- **Route A reaches exactly the same 25.** The 13 "genuinely mixed" entries that route B allows
  in principle (`x` in the integrand) all have `x` inside the radicand, so neither route reaches
  them.

**The 25 entries and their expected answers** (`rubi_expected`, `scripts/make_expcorpus.py`'s
rule, on Rubi's antiderivatives; `~/scratch/adr10/v1/expect25.py`, Appendix C): **all 25
`integral`.**

| expected | entries |
|---|---|
| **`integral`** (25) | R-exp-1047, 1053, 1054, 1065, 1080, 1083, 1084, 1093, 1140, 1141, 1185, 1191, 1192, 1193, 1223; R-log-270, 272, 275, 276, 277, 285, 287, 288, 289, 442 |

**End to end already (the draft, with an untrusted prototype front end).**
`~/scratch/adr10/v1/proto_sub.py` (ADR 0009's front end plus rule 2′; Appendix C) translated
all 25, passed its own numerical cross-check on each, and wrote `SubInput`s and certificates.
- **The prototype's check is weaker than ADR 0009's rule 3** (review R1): 4 points, all on
  `x > 0`; no comparison of step arguments; steps `i ≥ 1` evaluated from SymPy's own subterms
  rather than the source's arguments, so a wrong source step argument changes no value it
  computes.
- **The 25 also pass rule 3 as signed off, extended with `θ₀`** (Decision 4): the reviewer's
  `corpus_check.py`, re-run for v2, prints `proto=pass rule3=pass` for all 25 (Appendix C).
- S4 uses rule 3 as signed off, not the prototype's check.

 Through
the draft's `rischSubWith`, **all 25 pass both checks and answer `integral`** (one `lake env lean`
run, 22 s including the draft). The 10 log entries run on exp towers (`x = exp X(t)`) and answer
too. The prototype is a stand-in for S4 (checklist item 6).

**Effect on answers.** The 25 move from "excluded" to an answer; none is a flip between
`integral` and `notElementary` (rule 14). T4 compares each with the table.

## What changes for users

- **A new entry point, `rischSubWith`.** `risch` and `rischG0With` are unchanged.
- **Input:** as ADR 0009's, plus the substitution's kind (`exp q` or `log`); the radicand and
  coordinate are in `θ₀`; the source's `gen 0` is `θ₀`.
- **Answers:** v1's four answers about the source integrand in `x`, `θ₀`, `y` (J3s, J4), or a
  refusal (ADR 0009's three reasons, same meaning).
- **The front end** (S4, untrusted): chooses `θ₀` (`q = 1/k`, `k` the least common denominator of
  the `r` in `exp(r·x)`; or `log x`), writes the radicand as `a(θ₀)` and the source by rule 2′,
  parametrizes with ADR 0009's code, writes the stored problem, cross-checks (ADR 0009's rule 3
  as signed off, extended with `θ₀`; step 0 evaluated as the principal `exp(q·x)` or `log x`;
  Decision 4). ADR 0009's rules 1–3 and residual-risk table
  apply, with one more row:

| risk | example | mitigation |
|---|---|---|
| a wrong `θ₀`-rewrite (rule 2′) in the source, a step argument or the radicand | `e^{2x}` written `θ₀³`; `e^{x/2}` written with `q = 1`; `e^{2x}` written `θ₀³` inside step 1's argument only (review R1 (b): passes the prototype's check and `checkSrcS`, and flips `integral` to `notElementary`) | rule 3 as signed off: the integrand and each step argument, rewritten by rule 2′, are compared with their SymPy originals at 12 points in three regions; a non-integer power is refused |

- **The front end's tests run by hand before any front-end merge**, as recorded in ADR 0009
  (lead, 2026-11-09).

## Stages, timeboxes, stop triggers

Weeks are focused person-weeks, as in ADRs 0003–0009.

| stage | content | Lean lines | weeks | timebox (calendar) | uncertainty |
|---|---|---|---|---|---|
| **S0** | this draft; checklist; independent review; **sign-off** | ~540 (done: draft + tests) | 1 | — | low |
| **S1** | E1–E6 verbatim from Appendix A; J1 (`IsParam.realize` and the chain rule), J2 (as `toT_eval`), J3, J8; the tests (Appendix B, including the review's killing tests R2 (a), (f), (g)) become `Test/G0SubChecks.lean` | 300–800 | 1–2 | **2 days** | low–medium (J1's chain rule) |
| **S2** | J4a (the two step-0 generators, then as G4a), J4, J3s, J3b, J6, J7, J9, J10; statement checks in `Test/G0SubAnswer.lean` | 400–1,000 | 1–3 | **3 days** | medium (J4a on `t` and `z`) |
| **S3** | J5 (as G5, with `x := ρ′(xImg)` and the scaled derivation) | 200–600 | 1–2 | **2 days** | medium |
| **S4** | the front end (Python, untrusted): rule 2′ (the one exception to rule 2), `θ₀`'s choice, the radicand in `θ₀`, the stored step 0; **the cross-check is ADR 0009's rule 3 as signed off (`g0q_frontend.crosscheck`, extended with `θ₀`; Decision 4), not the prototype's**; inputs outside rule 2′ are refused, not crashed on (a constant inside an exp argument, as in `√(1 + e^{x+1})·eˣ`; `r/q ∉ ℤ`; review R5), and kept as negative controls; tests with negative controls (a wrong `θ₀` power, a wrong `q`, a constant in step 0, **review R1 (b)'s wrong translation: `e^{2x}` written `θ₀³` in step 1's argument**, Appendix B's forgeries reused); run by hand before merging | 0 (Python 200–500) | 1 | **2 days** | low (the prototype exists) |
| **S5** | corpus: the runner for the 25 entries against their expected answers, records, rule-14 notes, `Test/G0SubCorpus.lean`; the README section, with the sentence: an input with no exponential at all, such as `∫ √(log x) dx`, runs on an exp tower through `rischSubWith`, so "never `unknown` on log towers" does not carry over to it (review R6) | 100–300 (generated) | 1 | **2 days** | low |

- **Total Lean: 1,000–2,700 lines (S1–S5), 5–9 focused weeks; timeboxes sum to 11 working days.**
  **Calendar guess: 1–2 weeks.**
- **Calibration:** ADR 0009's S2b and S4, which these stages mirror, came in at 107 and 541 lines
  against 400–1,200 and 500–1,500, each in under a day against 3–4-day timeboxes.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (S1).** Stop at 2 days or 800 lines.
  - **T2 (S2, S3).** Stop at 3 days or 1,000 lines for S2, 2 days or 600 lines for S3. Fallback:
    report the failing generator case of J4a.
  - **T3.** If any statement turns out false, stop. Do not patch the text; bring the
    counterexample.
  - **T4 (rule 14).** S5 compares each entry's answer with the table (25 `integral`). On any
    difference, `unknown`, refusal of an expected entry, or translated entry outside the table:
    stop and report before committing.
  - **T5 (scope).** Stop if anything needs route A's descent lemma, a `Differential` instance on
    a subfield, an algebraic step in `Tower`, a radical over two steps, number-field constants,
    a checked rewrite of a step argument, or **any change to ADR 0009's signed-off definitions
    or statements**.
  - **T6 (parallel work).** Stop and re-check J3s, J3b, J5, J6, J7, J10 and E6 if anything
    changes ADR 0009's T6 list (`risch_sound`, `risch_ne_internal`, `risch_unknown_sound`,
    `risch_ne_unknown_of_logTower`, `exists_realization`, and the definitions they use), or
    ADR 0009's definitions and lemmas this draft reuses: `XYExpr`, `Source`, `ParamCert`,
    `checkParam`, `argsTop`, `genAt`, `from0`, `genVal`, `Scaled`, `RefuseReason`, G2,
    `IsParam.realize`, `toT_eval`, `deriv_of_steps`, `steps_of_deriv`, `StepHolds`. **ADR 0009's
    follow-up (align `XYExpr` with ADR 0008's `Expr`) is such a change:** whichever lands second
    re-checks the other.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

| stage / checker | input | witness or problem data | source |
|---|---|---|---|
| `checkParamS` | `inp.n`, `inp.a`, `inp.coord` | problem data | the input |
| | `c.X`, `c.Y` | **witness** | producer (untrusted) |
| `checkSrcS` | `inp.kind`, `inp.src`, `inp.T`, `inp.f` | problem data | the input |
| | `c.X`, `c.Y` (through `toTS`, and step 0's stored argument `X(t)`) | witness, **unique** among passing ones (J8) | — |
| `wS`, `gOfS` | `inp.f`, `inp.kind` | problem data | the input |
| | `c.X` | witness, unique (J8) | — |
| `risch` call | `inp.T` | problem data, **checked against the source** (step 0 included) | the input |
| | `gOfS inp c` | **computed** from `f`, the kind and the witness | — |
| `unknown`'s cited questions | `PLDQ inp.T` list | **computed** by `risch` from `(T, gOfS inp c)` | not supplied; J3b states them as the run's |
| `rischSubCore` | `solve`, `prod` | the solver and an untrusted producer | statements hold for every `prod`; J7 for every `solve` |

- **No problem data is supplied by a witness.** The stored step 0's argument is `X(t)` exactly,
  where `X` is the unique checked witness: the step is determined by the input and the check.
- **`q` (and `coord`) are front-end choices that the cited questions depend on.** For an input
  with only `eˣ`, both `θ₀ = eˣ` and `θ₀ = e^{x/2}` are honest. As with `coord` in ADR 0009
  (review R2, accepted reading of rule 9c), sub-problems are computed by the run from the input,
  `kind` included, and J3b holds for every `kind`. The check ties `q` to the source: step 0's
  argument must be `q·x` in value.

### 2. Degenerate settings (machine-checked; Appendix B)

| setting | result | backed by |
|---|---|---|
| `q = 0` | rejected (`SubKind.ok`); **also rejected without that clause** (`x ↦ 0`, and step 0's argument cannot be `z`). The clause is redundant for the outcome and kept so that J4a's `w ≠ 0` is direct; the mutant removing it survives (Appendix C) | `#guard`s (both) |
| no steps (`m = 0`); a stored step with no source step | rejected | `#guard`s |
| the wrong substitution kind; source step 0 of the wrong kind; stored step 0 not inverted | rejected | `#guard`s |
| **a constant in the stored step 0** (`log(2·X(t))`: the same derivative) | rejected, conservatively (Decision 1; accepting it would leave J4a, J4, J3s true) | `#guard` (and an expectation mutant) |
| **a constant in the source step 0** (`e^{x+1}`; `log(2x)`) | rejected, conservatively (Decision 1) | `#guard`s |
| **a later stored step of the wrong kind, or with an argument other than the source's** (`exp(t)`, or `log(2t)`, for the source's `log y`) | rejected | `#guard`s (review R2 (f), (g); the only tests of the two `i ≥ 1` clauses) |
| **the scale factor's `1/q`** (`q = 1/2`) | `gOfS` has the factor `2` | `#guard` (review R2 (a); the only `gOfS` guard with `q ≠ 1`) |
| `q` disagreeing with step 0's argument (`exp(2x)` with `q = 1`); the honest `q = 2`, `q = 1/2` | rejected; accepted | `#guard`s |
| step 0's argument naming `θ₀` (`θ₀ = exp θ₀`) | rejected | `#guard` |
| `x` and `θ₀` confused in the source (`1/θ₀` for `1/x`, log case) | rejected | `#guard` |
| **forgery: an inverse of zero in the source with stored integrand `0`** (`0⁻¹ = 0` in a field) | rejected (only by `toTS`'s zero check; found by the `invNoZero` mutant, now a permanent test) | `#guard` |
| a generator beyond the tower; a dropped factor | rejected | `#guard`s |
| `n = 1` (`y = θ₀`, `∫ x dx` through `θ₀ = log x`) | honest, `integral` | `#guard`s |
| zero integrand | `integral` | `#guard` |
| a log-constant relation stored literally (`log(eˣ) = x`: `log X(t)` twice) | both checks pass; v1 answers `invalidTower` | `#guard`s |
| ADR 0009's certificate degeneracies (`n = 0`, perfect powers, constant `X`, …) | unchanged: `checkParamS` is `checkParam` | ADR 0009's `Test/G0Checks.lean` |
| characteristic `p`; zero derivation | not applicable: `Lvl 0` is over ℚ; `x_deriv : x′ = 1`; `w ≠ 0` (J4a) | — |
| any `T`, any `f` above step 0 | allowed: `risch` is sound on every tower | `#guard` (invalidTower path) |

### 3. Honest-input controls (every reject or "no" exit)

- **`checkSrcS` false:** every path input passes (3 corpus entries by hand, 25 by the prototype,
  5 synthetic: `x` in the integrand, a log step above, `q = 1/2`, `∫ √(log x)`, `∫ x`).
- **`refused noCertificate`, `certificateRejected`, `sourceMismatch`:** only on failing inputs;
  each refusal has its honest input passing.
- **`notElementary`:** reached by `∫ √(log x) dx` (`√π·erfi`); the 25 corpus entries and the
  integrable synthetic inputs do not reach it.

### 4. No unstated signatures

Every stage has a stated lemma: the certificate check (J1, J8; G1b), the source check (J2, J3),
the scaling (G2), the transfer (J4a, J4), the run (J3s, J3b, J6, J7, J9, J10), non-vacuity (J5).
The producer and the SymPy → source step are untrusted, as in ADR 0009.

### 5. Path coverage

| exit | statement | end-to-end test (Appendix B) |
|---|---|---|
| `refused noCertificate` | J9 | `#guard` (producer `none`) |
| `refused certificateRejected` | J9 | `#guard` (`Y` negated) |
| `refused sourceMismatch` | J9 | `#guard` (dropped factor) |
| `answer … integral` | J3s via J4 | R-exp-1084 (`n = 2`, log tower), R-exp-1140 (`n = 3`), R-log-270 (exp tower); synthetic: `x` in the integrand, a log step above (a log tower: J10's class), `q = 1/2`, `∫ x dx`; **and the 25 corpus entries with the prototype front end** |
| `answer … notElementary` | J3s via J4 | `∫ √(log x) dx` |
| `answer … invalidTower` | J3s | `log(eˣ)` stored literally |
| `answer … unknown` | J3b, J7 | **no end-to-end input** (as in ADR 0009). Pass-through with a constructed solver: one cited question about the log case's exp step comes through as `unknown 1`; refusals come before the solver |

The README gains a section at S5; no README claim about `risch` or G0-Q changes.

### 6. Stand-ins

- The path tests hand-supply certificates and sources; the corpus run uses the prototype
  front end (`proto_sub.py`). S4 replaces it, and S5 re-runs all of them with S4's output.
- The `unknown` test's solver is constructed (no input exists).

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a certificate is accepted whose `X, Y` do not invert `coord` in a realization | the transformed problem is about another function | `checkParamS_sound`, `checkParamS_unique` |
| **the stored step 0 fixes a constant** (`log(2·X(t))`, or `θ₀ = e^{x+1}` in the source) | a stored problem that is not literally the source (harmless in the semantics, review R4; rejected conservatively) | `checkSrcS_sound`, `rischSub_refused_iff` |
| **`x`'s image in `t` is not the realization's `x`** (`z` vs `z/q`) | integrand values read at the wrong `x` | `toTS_sound`, `checkSrcS_sound` |
| the stored integrand or a later step is not the source | an answer about another integrand | `checkSrcS_sound`, `toTS_sound`, `rischSub_sound` |
| a source expression's value is misread (inverse of zero, a generator out of range, `gen 0` vs `z`) | the meaning lemma fails silently | `toTS_sound`, `checkSrcS_sound` |
| **the scale factor is wrong** (`X′` without `1/(qX)`, or without `z`) | v1 decides a different integral | `rischSub_answer_iff`, `toRealization_ρ` |
| `w = 0` (`q = 0`, constant `X`) | the zero derivation; vacuous answers | `w_ne_zero`, `exists_subRealization` |
| the transferred realization changes constants or the derivation | v1's answer applies to the wrong field | `toRealization_ρ`, `rischSub_answer_iff` |
| a statement uses `L`'s derivation where the scaled one is meant | a true-looking statement about the wrong derivation | `rischSub_answer_iff`, `hasElementaryIntegral_scale_iff` (typed in `Scaled`) |
| the sub-problem depends on the chosen witness (rule 9c) | `unknown` cites chosen questions | `checkParamS_unique`, `rischSub_unknown_sound` |
| the solver's answer is altered on the way out | an answer the solver did not give | `rischSubCore_answer` |
| a refusal read as a claim, or confused with `unknown` | an overclaim | `rischSub_refused_iff` |
| no realization exists | every statement holds vacuously | `exists_subRealization` |
| internal errors pass through; log towers answer `unknown` | lost totality or completeness | `rischSub_ne_internal`, `rischSub_correct_logTower` |

**Not excluded by a lemma** (residual risk): SymPy → (`kind`, `n`, `a`, `src`), including
rule 2′; mitigated by rules 1–3, with rule 3 as signed off: the integrand and each step argument,
rewritten by rule 2′, are compared with their SymPy originals at 12 points in three regions
(Decision 4). **The log case's exp tower is not covered by
J6/J10's "never `unknown`"**: an `unknown` there is sound (J3b) but incomplete; the 10 corpus
entries all answer.

`check_failure_sites.py` output: Appendix C.

## Review of draft v1 (2026-11-09)

Independent top-level review of v1 (`d94b551`): `notes/reviews/2026-11-09-adr10.md` (REPORT.md
verbatim, resolutions, provenance). Verdict: "Ready for sign-off once R1 is fixed in the text. R1
needs no change to any definition or statement." The lead's instructions (2026-11-09) were to
resolve R1–R6 as below. **No definition or statement changed** (Appendix A identical to v1's).

| finding | resolution |
|---|---|
| **R1** (medium) the prototype's cross-check is weaker than ADR 0009's rule 3; rule 2′ conflicts with rule 2 | **Fixed in the text and S4.** Decision 4 states rule 2′ as the one exception to ADR 0009's rule 2, with the step-0 evaluation rule; S4 must use rule 3 as signed off (`g0q_frontend.crosscheck`, extended with `θ₀`), not the prototype's check. "Corpus impact" says the prototype's check was weaker and the 25 also pass the full one (re-run for v2). R1 (b)'s wrong translation is one of S4's permanent negative controls. The residual-risk row's mitigation is reworded as proposed, and so is the "not excluded by a lemma" list |
| **R2** (low) three clauses with no killing test | **Added** the review's tests (a), (f), (g) to Appendix B (and so to S1's `Test/G0SubChecks.lean`). The review's 11 draft mutants are now in Appendix C: all 11 killed |
| **R3** (low) route A's log-case cell | **Corrected:** route A's log case is route B's log case with `x`-freeness checked; the estimate row says route A's figure is for the exp case |
| **R4** (low) the reason for rejecting constants in step 0 | **Replaced** by the conservative reason (Decision 1, checklist item 2, the failure-site row) |
| **R5** (low) the prototype crashes on some inputs | **S4** refuses them (a constant inside an exp argument; `r/q ∉ ℤ`) and keeps them as negative controls |
| **R6** (information) J6/J10 on the log case | **S5's README section** gets the review's sentence |

## Lead's answers (2026-11-09)

1. **Route B.**
2. **Rule 2′ is acceptable as residual risk**, given rule 3 as signed off (R1; Decision 4).
3. **Keep the `q ≠ 0` clause**, as documented (its mutant survives by design).
4. **The log case as stated in J6/J10 is acceptable.**
5. **The file layout is fine:** `Risch/G0/Sub/` (Defs, Source, Answer, Exists) and
   `Test/G0Sub*.lean`.

---

## Appendix A: the Lean draft (`~/scratch/adr10/v2/Draft.lean`, verbatim; identical to v1's)

```lean
import Risch

/-!
# ADR 0010 draft: G0-Q through the substitution `θ = e^{qx}` or `θ = log x`

The radical sits over a first step `θ₀`: `yⁿ = a(θ₀)` with `θ₀ = exp(q·x)` (`q ∈ ℚ`, `q ≠ 0`) or
`θ₀ = log x`. A checked parametrization `θ₀ = X(t)`, `y = Y(t)` (ADR 0009's `ParamCert` and
`checkParam`, unchanged) makes `ℚ(θ₀, y) = ℚ(t)`. Then `x` itself is stored as the **first v1
step over `ℚ(t)`, inverted**:
- `θ₀ = exp(q·x)`: `z = q·x = log X(t)`, a log step; `x ↦ z/q`;
- `θ₀ = log x`: `z = x = exp X(t)`, an exp step; `x ↦ z`;

and the source's further steps follow. With the derivation scaled so that `t′ = 1`
(`w = X′(t)/(q·X(t))` or `w = z·X′(t)`), this is an ordinary v1 problem `(T, f·w)`. G2 (ADR 0009)
transfers the answer. No descent lemma is needed (the alternative, route A, in the ADR).

Definitions E1–E6 and statements J1–J10 for sign-off. Proofs are `sorry` (draft).
-/

universe u

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## E1: the input -/

/-- **E1.** The substituted step `θ₀`: `θ₀ = exp(q·x)` or `θ₀ = log x`. -/
inductive SubKind where
  | exp (q : ℚ)
  | log
  deriving DecidableEq, Repr

/-- The kind of the source step `θ₀`. -/
def SubKind.srcKind : SubKind → StepKind
  | .exp _ => .exp
  | .log => .log

/-- The kind of the stored step that inverts it: `q·x = log θ₀`, or `x = exp θ₀`. -/
def SubKind.storedKind : SubKind → StepKind
  | .exp _ => .log
  | .log => .exp

/-- **E1.** The problem: the radical `yⁿ = a(θ₀)` (`a ∈ ℚ(u)`, `u` read as `θ₀`), the
coordinate `t = Σ coord[i](θ₀)·yⁱ`, the substituted step's kind, the source (in `x`, `y` and the
generators; **`gen 0` is `θ₀`**, whose step is the source's step 0), and the stored v1 tower `T`
with integrand `f`, written in `t`: step 0 of `T` is `x`'s inverted step, steps `1…` are the
source's steps `1…`. All problem data; nothing here is a witness. -/
structure SubInput where
  n : ℕ
  a : Lvl 0
  coord : List (Lvl 0)
  kind : SubKind
  src : Source
  m : ℕ
  T : Tower m
  f : Lvl m

/-- The fields `checkParam` reads, as ADR 0009's input. -/
def SubInput.toG0 (inp : SubInput) : G0Input :=
  ⟨inp.n, inp.a, inp.coord, inp.src, inp.m, inp.T, inp.f⟩

/-! ## E2, E3: the certificate check and the source check -/

/-- **E2.** The certificate check: ADR 0009's `checkParam` (D3), unchanged, on `yⁿ = a(u)`. -/
def checkParamS (inp : SubInput) (c : ParamCert) : Bool :=
  checkParam inp.toG0 c

/-- The stored step 0's generator `z` at level `m` (`0` if `m = 0`, never used so). -/
def zTop (m : ℕ) : Lvl m :=
  (genAt m 0).getD 0

/-- `x` written in `t`: `z/q` or `z`. -/
def xImg : SubKind → (m : ℕ) → Lvl m
  | .exp q, m => ((q⁻¹ : ℚ) : Lvl m) * zTop m
  | .log, m => zTop m

/-- **E3.** A source expression written in `t`: `x ↦ xImg`, `y ↦ Y(t)`, `gen 0 = θ₀ ↦ X(t)`,
`gen (i+1) ↦ t_{i+2}` (stored level `i + 2`). `none` if a generator is out of range or an
inverse's argument is `0`. -/
def toTS (k : SubKind) (c : ParamCert) (m : ℕ) : XYExpr → Option (Lvl m)
  | .x => some (xImg k m)
  | .y => some (from0 m c.Y)
  | .gen 0 => some (from0 m c.X)
  | .gen (i + 1) => genAt m (i + 1)
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← toTS k c m a) + (← toTS k c m b))
  | .neg a => do pure (-(← toTS k c m a))
  | .mul a b => do pure ((← toTS k c m a) * (← toTS k c m b))
  | .inv a => do
      let v ← toTS k c m a
      if v = 0 then none else pure v⁻¹
  | .pow a k' => do pure ((← toTS k c m a) ^ k')

/-- `q ≠ 0` for `exp(q·x)`. -/
def SubKind.ok : SubKind → Bool
  | .exp q => decide (q ≠ 0)
  | .log => true

/-- **E3.** One step of the source check, at index `i`:
- `i = 0` (`θ₀`): the source step has the substitution's kind, and its argument, written in `t`,
  **is `z`** (so `exp(q·x)` with `x ↦ z/q`, or `log x` with `x ↦ z`); the stored step 0 has the
  inverted kind and argument **`X(t)`**;
- `i ≥ 1`: as ADR 0009's `checkSrc`: the same kind, and the source argument written in `t`
  equals the stored one (no rewriting). -/
def stepOK (inp : SubInput) (c : ParamCert) (q : (SrcStep × (StepKind × Lvl inp.m)) × ℕ) :
    Bool :=
  if q.2 = 0 then
    decide (q.1.1.kind = inp.kind.srcKind) &&
    decide (toTS inp.kind c inp.m q.1.1.arg = some (zTop inp.m)) &&
    decide (q.1.2.1 = inp.kind.storedKind) && decide (q.1.2.2 = from0 inp.m c.X)
  else
    decide (q.1.1.kind = q.1.2.1) && decide (toTS inp.kind c inp.m q.1.1.arg = some q.1.2.2)

/-- **E3. The source check:** `q ≠ 0`; at least one step; as many source steps as stored ones;
each step by `stepOK`; the integrand written in `t` equals the stored `f`. -/
def checkSrcS (inp : SubInput) (c : ParamCert) : Bool :=
  inp.kind.ok && decide (1 ≤ inp.m) && decide (inp.src.steps.length = inp.m) &&
  (inp.src.steps.zip (argsTop inp.T)).zipIdx.all (stepOK inp c) &&
  decide (toTS inp.kind c inp.m inp.src.f = some inp.f)

/-- **E3.** The scale factor `w` (`t′ = 1` under `w·D`): `X′(t)/(q·X(t))` for `exp(q·x)`,
`z·X′(t)` for `log x`. Computed from the problem and the witness. -/
def wS (inp : SubInput) (c : ParamCert) : Lvl inp.m :=
  from0 inp.m (Tower.base.D c.X) *
    match inp.kind with
    | .exp q => (((q : ℚ) : Lvl inp.m) * from0 inp.m c.X)⁻¹
    | .log => zTop inp.m

/-- The transformed integrand `f·w`. -/
def gOfS (inp : SubInput) (c : ParamCert) : Lvl inp.m :=
  inp.f * wS inp c

/-! ## E4: the answer and the run -/

/-- **E4.** ADR 0009's refusal reasons, unchanged; the answer carries both checks. -/
inductive SubResult (inp : SubInput) where
  | answer (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
      (r : RischResult inp.T (gOfS inp c))
  | refused (why : RefuseReason)

/-- **E4.** The run with a given solver, for any (untrusted) producer. -/
def rischSubCore (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : SubInput → Option ParamCert) (inp : SubInput) : SubResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkParamS inp c = true then
      if hs : checkSrcS inp c = true then .answer c hc hs (solve inp.T (gOfS inp c))
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **E4.** The run: `rischSubCore` with v1's `risch`. -/
def rischSubWith (prod : SubInput → Option ParamCert) (inp : SubInput) : SubResult inp :=
  rischSubCore (fun T g => risch T g) prod inp

/-! ## E5, E6: meaning -/

/-- The source's generators: `gen 0 = θ₀ = ev u`; `gen (i+1)` is the stored level `i + 2`. -/
def srcGen {m : ℕ} {L : Type u} [Field L] (ρ : Lvl m →+* L) (ev : Lvl 0 →+* L) : ℕ → L
  | 0 => ev (Lvl.x 0)
  | i + 1 => genVal ρ (i + 1)

/-- **E5.** A realization, **stated in `x`, `θ₀` and `y`**: `x′ = 1`; `yⁿ = a(θ₀)`; each source
generator (`θ₀` included) satisfies the exp or log equation of its source argument, evaluated in
`x`, `y` and the generators. `ρ` embeds the stored levels with `t ↦ coord(θ₀, y)` and
`xImg ↦ x`; `ev` is `ℚ(u) → L`, `u ↦ θ₀`. No derivative is stated in terms of `t` or `z`. -/
structure SubRealization (inp : SubInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ρ : Lvl inp.m →+* L
  ev : Lvl 0 →+* L
  x : L
  y : L
  x_deriv : x′ = 1
  x_img : ρ (xImg inp.kind inp.m) = x
  rad : y ^ inp.n = ev inp.a
  coord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  steps : ∀ (i : ℕ) (s : SrcStep), inp.src.steps[i]? = some s →
    match s.kind with
    | .log => (srcGen ρ ev i)′ = Differential.logDeriv (s.arg.eval x y (srcGen ρ ev))
    | .exp => (srcGen ρ ev i)′ = (s.arg.eval x y (srcGen ρ ev))′ * srcGen ρ ev i
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- A source expression's value in a realization. -/
def SubRealization.srcVal {inp : SubInput} (R : SubRealization inp C L) (e : XYExpr) : L :=
  e.eval R.x R.y (srcGen R.ρ R.ev)

/-- The scale factor of a realization. -/
def SubRealization.w {inp : SubInput} (R : SubRealization inp C L) (c : ParamCert) : L :=
  R.ρ (wS inp c)

/-- **E6.** What an answer means: about the **source** integrand, in `x`, `θ₀` and `y`. -/
def SubResult.Holds {inp : SubInput} (R : SubRealization inp C L) : SubResult inp → Prop
  | .answer _ _ _ (.integral _ _) => HasElementaryIntegral L (R.srcVal inp.src.f)
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True

/-! ## Statements for sign-off (J1–J10) -/

/-- **J1.** A checked certificate gives, in every realization, `θ₀ = X(t)`, `y = Y(t)`, and the
chain rule `X′(t)·t′ = θ₀′`. -/
theorem checkParamS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (R : SubRealization inp C L) :
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.ρ (from0 inp.m (Tower.base.D c.X)) * (R.ρ (from0 inp.m (Lvl.x 0)))′ =
        (R.ev (Lvl.x 0))′ := sorry

/-- **J2 (the meaning lemma).** With a checked certificate, `ρ(toTS e) = ⟦e⟧(x, y, θ)`. -/
theorem toTS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (R : SubRealization inp C L) {e : XYExpr} {v : Lvl inp.m}
    (he : toTS inp.kind c inp.m e = some v) : R.ρ v = R.srcVal e := sorry

/-- **J3.** With both checks: `ρ f` is the source integrand; step 0 of the source has the
substitution's kind and its argument's value is `ρ z`, and the stored step 0 is the inverted
kind with argument `X(t)`; every later stored step is its source step. -/
theorem checkSrcS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L) :
    R.ρ inp.f = R.srcVal inp.src.f ∧
    (∃ s, inp.src.steps[0]? = some s ∧ s.kind = inp.kind.srcKind ∧
      R.ρ (zTop inp.m) = R.srcVal s.arg ∧
      (argsTop inp.T)[0]? = some (inp.kind.storedKind, from0 inp.m c.X)) ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i + 1]? = some s →
      (argsTop inp.T)[i + 1]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg := sorry

/-- **J4a, part 1.** With both checks, the scale factor is not `0`. -/
theorem SubRealization.w_ne_zero {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) : R.w c ≠ 0 := sorry

/-- **J4a.** With both checks, a realization is a v1 realization of `T` in `Scaled L w`. -/
noncomputable def SubRealization.toRealization {inp : SubInput} (R : SubRealization inp C L)
    {c : ParamCert} (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) :
    Realization inp.T C (Scaled L (R.w c)) := sorry

/-- **J4a′.** With the same embedding. -/
theorem toRealization_ρ {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) (g : Lvl inp.m) :
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) := sorry

/-- **J4 (the answer correspondence).** -/
theorem rischSub_answer_iff {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L) :
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOfS inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOfS inp c))) := sorry

/-- **J3s (soundness).** Every answer holds in every realization, for every producer. -/
theorem rischSub_sound (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) : (rischSubWith prod inp).Holds R := sorry

/-- **J3b.** `unknown` with cited questions none of which holds: not elementary. -/
theorem rischSub_unknown_sound (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischSubWith prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (R : SubRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) := sorry

/-- **J5 (non-vacuity).** Both checks and a regular tower give realizations over every
algebraically closed `C` of characteristic 0. -/
theorem exists_subRealization {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L) := sorry

/-- **J6.** Never `notYetImplemented` or `internalError`; never `unknown` on a log tower. -/
theorem rischSub_ne_internal (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubWith prod inp = .answer c hc hs r) :
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) := sorry

/-- **J7 (pass-through).** For every solver. -/
theorem rischSubCore_answer (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : SubInput → Option ParamCert) (inp : SubInput) (c : ParamCert)
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubCore solve prod inp = .answer c hc hs r) :
    prod inp = some c ∧ r = solve inp.T (gOfS inp c) := sorry

/-- **J8 (rule 9c).** Two checked certificates are equal (G8 on `toG0`). -/
theorem checkParamS_unique {inp : SubInput} {c₁ c₂ : ParamCert}
    (h₁ : checkParamS inp c₁ = true) (h₂ : checkParamS inp c₂ = true) : c₁ = c₂ := sorry

/-- **J9.** The refusals, exactly. -/
theorem rischSub_refused_iff (prod : SubInput → Option ParamCert) (inp : SubInput) :
    (rischSubWith prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSubWith prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = false) ∧
    (rischSubWith prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = true ∧ checkSrcS inp c = false) := sorry

/-- **J10.** Log towers (the `exp(q·x)` substitution with log steps above), combined. -/
theorem rischSub_correct_logTower (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (hp : prod inp = some c) (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : SubRealization inp C L),
      (rischSubWith prod inp).Holds R) ∧
    ∀ r, rischSubWith prod inp ≠ .answer c hc hs (.unknown r) := sorry

end Risch.G0.Sub
```

## Appendix B: the tests (`~/scratch/adr10/v2/Tests.lean`, verbatim; v1's plus review R2's (a), (f), (g))

Appended to Appendix A as `DraftTests.lean`.

```lean
/-! ## Tests (ADR 0010 draft; appended to the draft as `DraftTests.lean`) -/

namespace Risch.G0.Sub.Tests

open Risch Risch.Run Risch.G0 Risch.G0.Sub

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
abbrev t : Lvl 0 := Lvl.x 0

def tag : {i : SubInput} → SubResult i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"

def run (c : ParamCert) (inp : SubInput) : String := tag (rischSubWith (fun _ => some c) inp)

open XYExpr in
abbrev X' := XYExpr.x
abbrev Y' := XYExpr.y
abbrev G (i : ℕ) := XYExpr.gen i
instance : Add XYExpr := ⟨.add⟩
instance : Mul XYExpr := ⟨.mul⟩
instance : Neg XYExpr := ⟨.neg⟩
instance : Sub XYExpr := ⟨fun a b => .add a (.neg b)⟩
instance : OfNat XYExpr n := ⟨.rat n⟩
def inv' (e : XYExpr) : XYExpr := .inv e

/-! ### R-exp-1084: `√(e^{2x} + 1)·eˣ` (θ₀ = eˣ, y² = θ₀² + 1, t = θ₀ + y) -/

/-- `θ₀ = (t² − 1)/(2t)`, `y = (t² + 1)/(2t)`. -/
def X1084 : Lvl 0 := qq 0 (1/2) * t - qq 0 (1/2) * t⁻¹
def Y1084 : Lvl 0 := qq 0 (1/2) * t + qq 0 (1/2) * t⁻¹
def c1084 : ParamCert := ⟨X1084, Y1084⟩
def S1084 : Source := ⟨[⟨.exp, X'⟩], G 0 * Y'⟩

def P1084 : SubInput :=
  { n := 2, a := t ^ 2 + 1, coord := [t, 1], kind := .exp 1, src := S1084,
    m := 1, T := Tower.base.snoc (.log X1084 (by decide +kernel)),
    f := from0 1 (X1084 * Y1084) }

#guard checkParamS P1084 c1084
#guard checkSrcS P1084 c1084
-- the transformed integrand is `f·X′/X = Y·X′`, at level 0
#guard decide ((show Lvl 1 from gOfS P1084 c1084) = from0 1 (Y1084 * Tower.base.D X1084))
#guard run c1084 P1084 == "integral"

/-! ### R-log-270: `√(log x + 1)/x` (θ₀ = log x, y² = θ₀ + 1, t = y) -/

def X270 : Lvl 0 := t ^ 2 - 1
def c270 : ParamCert := ⟨X270, t⟩
def P270 : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y' * inv' X'⟩,
    m := 1, T := Tower.base.snoc (.exp X270), f := tl 1 * (th 1 0)⁻¹ }

#guard checkParamS P270 c270
#guard checkSrcS P270 c270
-- `w = z·X′(t)`: the transformed integrand is `t·z⁻¹·2t·z = 2t²`
#guard decide ((show Lvl 1 from gOfS P270 c270) = qq 1 2 * tl 1 ^ 2)
#guard run c270 P270 == "integral"

/-! ### R-exp-1140: `e^{2x}/(eˣ + 1)^{1/3}` (n = 3; `e^{2x}` written `θ₀²`, front-end rule 2′) -/

def X1140 : Lvl 0 := t ^ 3 - 1
def c1140 : ParamCert := ⟨X1140, t⟩
def P1140 : SubInput :=
  { n := 3, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩], .pow (G 0) 2 * inv' Y'⟩,
    m := 1, T := Tower.base.snoc (.log X1140 (by decide +kernel)),
    f := from0 1 (X1140 ^ 2 * t⁻¹) }

#guard checkSrcS P1140 c1140
#guard run c1140 P1140 == "integral"

/-! ### Synthetic: `x` present, a step above, `q ≠ 1`, `notElementary` -/

/-- `∫ (y + x·θ₀/(2y))` with `θ₀ = eˣ`, `y² = 1 + θ₀`: `= x·y`. `x` is in the integrand. -/
def Xs : Lvl 0 := t ^ 2 - 1
def cs : ParamCert := ⟨Xs, t⟩
def Pxs : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩], Y' + X' * G 0 * inv' (2 * Y')⟩,
    m := 1, T := Tower.base.snoc (.log Xs (by decide +kernel)),
    f := tl 1 + th 1 0 * from0 1 Xs * (qq 1 2 * tl 1)⁻¹ }
#guard checkSrcS Pxs cs
#guard run cs Pxs == "integral"

/-- A log step above: `∫ (log y + x·θ₀/(2(1 + θ₀)))  = x·log y`; the tower `ℚ(t)(log(t²−1))(log t)`
is a log tower. -/
def Pstep : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩, ⟨.log, Y'⟩], G 1 + X' * G 0 * inv' (2 * (1 + G 0))⟩,
    m := 2, T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.log (tl 1) (by decide +kernel)),
    f := th 2 1 + th 2 0 * from0 2 Xs * (qq 2 2 * (1 + from0 2 Xs))⁻¹ }
#guard checkSrcS Pstep cs
example : Pstep.T.IsLogTower := by simp [Pstep, Tower.IsLogTower]
#guard run cs Pstep == "integral"

/-- `q = 1/2`: `θ₀ = e^{x/2}`, `∫ θ₀·√(1 + θ₀) = (4/3)(1 + θ₀)^{3/2}`; `x ↦ 2z`. -/
def Phalf : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp (1/2),
    src := ⟨[⟨.exp, qq0 X'⟩], G 0 * Y'⟩,
    m := 1, T := Tower.base.snoc (.log Xs (by decide +kernel)), f := from0 1 (Xs * t) }
  where qq0 (e : XYExpr) : XYExpr := .mul (.rat (1/2)) e
#guard checkSrcS Phalf cs
#guard run cs Phalf == "integral"
-- the scale factor's `1/q` (review R2 (a); the only guard on `gOfS` with `q ≠ 1`; kills `wNoQ`):
-- `g = f·X′/(q·X)` with `f = X·t`, `q = 1/2`
#guard decide ((show Lvl 1 from gOfS Phalf cs) = from0 1 (Xs * t * Tower.base.D Xs * (qq 0 2) * Xs⁻¹))

/-- `∫ √(log x) dx` is not elementary (`√π·erfi`): `θ₀ = log x = t²`, `g = 2t²·e^{t²}`. -/
def Psqrtlog : SubInput :=
  { n := 2, a := t, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y'⟩,
    m := 1, T := Tower.base.snoc (.exp (t ^ 2)), f := tl 1 }
def csl : ParamCert := ⟨t ^ 2, t⟩
#guard checkSrcS Psqrtlog csl
#guard run csl Psqrtlog == "notElementary"

/-- `∫ x dx` via `θ₀ = log x` (`n = 1`, `y = θ₀`): an exp tower, `g = z²`. -/
def Pxlog : SubInput :=
  { n := 1, a := t, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], X'⟩,
    m := 1, T := Tower.base.snoc (.exp t), f := th 1 0 }
def cxl : ParamCert := ⟨t, t⟩
#guard checkParamS Pxlog cxl
#guard checkSrcS Pxlog cxl
#guard run cxl Pxlog == "integral"

-- zero integrand
#guard run c1084 { P1084 with src := ⟨S1084.steps, 0⟩, f := 0 } == "integral"

/-! ### Degenerate settings and forgeries (each `checkSrcS = false` unless stated) -/

-- `q = 0`: `x ↦ 0`
#guard !checkSrcS { P1084 with kind := .exp 0 } c1084
-- no steps (`m = 0`), and no source step for a stored one
#guard !checkSrcS { P1084 with src := ⟨[], G 0 * Y'⟩, m := 0, T := .base, f := from0 0 (X1084 * Y1084) } c1084
#guard !checkSrcS { P1084 with src := ⟨[], G 0 * Y'⟩ } c1084
-- the wrong substitution kind (log for an exp source step)
#guard !checkSrcS { P1084 with kind := .log } c1084
-- source step 0 of the wrong kind
#guard !checkSrcS { P1084 with src := ⟨[⟨.log, X'⟩], G 0 * Y'⟩ } c1084
-- the stored step 0 not inverted (`exp X(t)` for `θ₀ = eˣ`)
#guard !checkSrcS { P1084 with T := Tower.base.snoc (.exp X1084) } c1084
-- **a constant in the stored step 0:** `log(2·X(t))` (same derivative; `z = x + log 2`)
#guard !checkSrcS { P1084 with T := Tower.base.snoc (.log (2 * X1084) (by decide +kernel)) } c1084
-- **a constant in the source step 0:** `θ₀ = e^{x+1}` (`= e·eˣ`), and `θ₀ = log(2x)`
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, X' + 1⟩], G 0 * Y'⟩ } c1084
#guard !checkSrcS { P270 with src := ⟨[⟨.log, 2 * X'⟩], Y' * inv' X'⟩ } c270
-- `q` disagreeing with the source argument (`e^{2x}` declared as `q = 1`), and the honest `q = 2`
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, 2 * X'⟩], G 0 * Y'⟩ } c1084
#guard checkSrcS { P1084 with src := ⟨[⟨.exp, 2 * X'⟩], G 0 * Y'⟩, kind := .exp 2 } c1084
-- step 0's argument naming `θ₀` itself (`θ₀ = exp(θ₀)`)
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, G 0⟩], G 0 * Y'⟩ } c1084
-- a dropped factor in the stored integrand
#guard !checkSrcS { P1084 with f := from0 1 X1084 } c1084
-- a generator beyond the tower, and an inverse of zero
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, G 1⟩ } c1084
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, inv' (X' - X')⟩ } c1084
-- **forgery:** an inverse of zero in the source, with the stored integrand `0` (`0⁻¹ = 0` in a
-- field, so only the `toTS` zero check rejects it)
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, inv' (X' - X')⟩, f := 0 } c1084
-- `q = 0` is also rejected without the `q ≠ 0` clause: `x ↦ 0`, and step 0's argument cannot
-- be `z` (the clause is kept for J4a's `w ≠ 0`; mutant `noKindOk` survives by design)
#guard !checkSrcS { P1084 with kind := .exp 0, src := ⟨[⟨.exp, 0 * X'⟩], G 0 * Y'⟩ } c1084
-- `x` and `θ₀` confused in the source (`1/θ₀` for `1/x`)
#guard !checkSrcS { P270 with src := ⟨[⟨.log, X'⟩], Y' * inv' (G 0)⟩ } c270
-- a stored step 1 of the wrong kind (`exp(t)` for the source's `log y`; review R2 (f); the only
-- test of the step-kind clause for `i ≥ 1`; kills `noKind1`)
#guard !checkSrcS { Pstep with T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.exp (tl 1)) } cs
-- a stored step 1 whose argument differs from the source's (`log(2t)` for `log y`; review R2 (g);
-- the only test of the step-argument clause for `i ≥ 1`; kills `noArg1`)
#guard !checkSrcS { Pstep with T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.log (qq 1 2 * tl 1) (by decide +kernel)) } cs
-- a corrupted certificate: `certificateRejected`; no certificate: `noCertificate`
#guard run ⟨X1084, -Y1084⟩ P1084 == "refused:certificateRejected"
#guard tag (rischSubWith (fun _ => none) P1084) == "refused:noCertificate"
#guard run c1084 { P1084 with f := from0 1 X1084 } == "refused:sourceMismatch"
-- **a log-constant relation** between `x`'s step and a source step (`log(eˣ) = x`), stored
-- literally: both checks pass and v1 answers `invalidTower`
def Plogexp : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩, ⟨.log, G 0⟩], G 1⟩,
    m := 2, T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc
      (.log (from0 1 Xs) (by decide +kernel)),
    f := th 2 1 }
#guard checkSrcS Plogexp cs
#guard run cs Plogexp == "invalidTower"

/-! ### `unknown`: pass-through with a constructed solver (no input makes `risch` answer it) -/

def fakeSolve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g
  | _, .snoc T (.exp b), _ => .unknown (.parametricLogDeriv [askAt T b 0 .degreeBound 0] (by simp))
  | _, _, _ => .unknown .notYetImplemented
-- the log-case stored tower ends in `x`'s exp step: one cited question comes through
#guard tag (rischSubCore fakeSolve (fun _ => some c270) P270) == "unknown 1"
#guard tag (rischSubCore fakeSolve (fun _ => some c1084) P1084) == "unknown other"
-- refusals come before the solver
#guard tag (rischSubCore fakeSolve (fun _ => some c1084) { P1084 with f := from0 1 X1084 }) ==
  "refused:sourceMismatch"
#guard tag (rischSubCore fakeSolve (fun _ => none) P270) == "refused:noCertificate"

end Risch.G0.Sub.Tests
```

## Appendix C: commands run (2026-11-09; v1's runs, then v2's)

All in `~/scratch/wt-adr10` (branch `adr10-subst`, from `origin/main` at `a2916d0`), with
`.lake/packages` symlinked from the shared checkout and `.lake/build` seeded from `wt-adr9`.

- `lake build Risch`: "Build completed successfully (3023 jobs)".
- **Corpus triage, both routes:** `~/venvs/risch/bin/python -I ~/scratch/adr10/triage_routes.py
  corpus/explog_excluded.json notes/research/v2-scope-triage.py` (committed as
  `notes/research/adr10-triage-routes.py`): "radical above exp/log: 46; route A: 25; route B: 25;
  both: 25". The 25 are the same entries; the 21 others are refused by both, for the reasons in
  "Corpus impact".
- **Expected answers:** `~/venvs/risch/bin/python -I ~/scratch/adr10/v1/expect25.py
  ~/scratch/wt-adr10 ~/scratch/exit/rubi` (ADR 0009's `expect24.py` with the 25 ids):
  `{'integral': 25}`.
- **Names:** `lake env lean ~/scratch/adr10/v1/Names.lean`: all 24 resolve
  (`Risch.deriv_eq_of_adjoin`, `Lvl.adjoin_gens`, `Tower.D_unique`, `exists_realization`,
  `risch_sound`, `risch_unknown_sound`, `risch_ne_internal`, `risch_ne_unknown_of_logTower`,
  `hasElementaryIntegral_scale_iff`, `IsParam.realize`, `checkParam_unique`, `checkParam_sound`,
  `checkParam_irreducible`, `toT_eval`, `deriv_of_steps`, `steps_of_deriv`,
  `OrigRealization.toRealization`, `StepHolds.scale`, `Scaled.constants_of`, `Scaled.gen_of`,
  `substHom`, `argsTop_length`, `Risch.liouville`, `hasElementaryIntegral_of_liouville`).
- `lake env lean ~/scratch/adr10/v1/Draft.lean`: exit 0, no errors, 15 `declaration uses 'sorry'`
  warnings (14 statements and J4a's definition).
- `lake env lean ~/scratch/adr10/v1/DraftTests.lean` (Draft + Tests): exit 0, no errors, the same
  15 warnings; 49 `#guard`s and one `example` pass (36 s).
- **v2:** `lake env lean ~/scratch/adr10/v2/DraftTests.lean` (v2's Draft, byte-identical to v1's,
  + Tests): exit 0, no errors, output exactly 15 lines, each ``declaration uses `sorry` ``; 52
  `#guard`s and one `example` pass (45 s).
- **The 25 corpus entries end to end:** `~/venvs/risch/bin/python -I
  ~/scratch/adr10/v1/proto_sub.py ~/scratch/wt-adr10 Draft.lean Corpus25.lean` (committed as
  `notes/research/adr10-proto-sub.py`): all 25 translated and cross-checked; then
  `lake env lean ~/scratch/adr10/v1/Corpus25.lean` (22 s): each prints
  `RESULT <id> integral true` (answer, `checkSrcS`), for all 25.
- **Mutants** (`~/scratch/adr10/v1/mkmut.py`): each is `DraftTests.lean` with one asserted
  single-occurrence replacement, in the draft part (`dmut/`, 15) or in an expected value
  (`emut/`, 6). A mutant is killed when the file fails (exit 1):

```
dmut/gen0IsZ exit=1 errors=15
dmut/invNoZero exit=1 errors=1
dmut/noIntegrand exit=1 errors=7
dmut/noKindOk exit=0 errors=0
dmut/noLen exit=1 errors=1
dmut/noMge1 exit=1 errors=1
dmut/noSrcKind0 exit=1 errors=1
dmut/noStep0Arg exit=1 errors=4
dmut/noStoredArg0 exit=1 errors=1
dmut/noStoredKind0 exit=1 errors=1
dmut/skipSrc exit=1 errors=2
dmut/storedNotInverted exit=1 errors=16
dmut/wLogNoZ exit=1 errors=3
dmut/wNoXprime exit=1 errors=5
dmut/xImgNoQ exit=1 errors=3
emut/E1084 exit=1 errors=1
emut/Egw270 exit=1 errors=1
emut/Elog2X exit=1 errors=1
emut/Elogexp exit=1 errors=1
emut/Eq2 exit=1 errors=1
emut/Esqrtlog exit=1 errors=1
```

  The draft mutants: `noKindOk` (the `q ≠ 0` clause removed), `noMge1`, `noLen`, `noSrcKind0`,
  `noStep0Arg`, `noStoredKind0`, `noStoredArg0`, `noIntegrand` (a `checkSrcS`/`stepOK` clause
  removed); `xImgNoQ` (`x ↦ z` for `exp q`); `gen0IsZ` (`gen 0 ↦ z` instead of `X(t)`);
  `wNoXprime`, `wLogNoZ` (the scale factor without `X′`, or without `z`); `storedNotInverted`
  (`storedKind (exp q) = exp`); `invNoZero` (`toTS` inverts zero); `skipSrc` (`sourceMismatch`
  relabelled). **`noKindOk` survives by design** (checklist item 2). In the first run
  `invNoZero` survived too; the forgery that kills it (an inverse of zero with stored `f = 0`)
  is now a test.
- **v2 mutants:** the 21 above regenerated on v2's `DraftTests.lean` (`mkmut.py`), plus the
  review's 11 draft mutants (`rmut/`, the reviewer's `mkmut2.py`): `noKind1`, `noArg1` (the
  `i ≥ 1` kind or argument clause removed), `wNoQ` (`X′/X` for `exp q`), `xImgQ` (`x ↦ q·z`),
  `step0Ximg` (step 0's argument compared with `xImg`), `gen0IsY`, `genOff`, `storedLogNotInv`,
  `zTopIsTop`, `storedArgY`, `wExpNoInvX`. Run by `~/scratch/adr10/v2/runall.sh`:

```
dmut/gen0IsZ exit=1 errors=15
dmut/invNoZero exit=1 errors=1
dmut/noIntegrand exit=1 errors=7
dmut/noKindOk exit=0 errors=0
dmut/noLen exit=1 errors=1
dmut/noMge1 exit=1 errors=1
dmut/noSrcKind0 exit=1 errors=1
dmut/noStep0Arg exit=1 errors=4
dmut/noStoredArg0 exit=1 errors=1
dmut/noStoredKind0 exit=1 errors=1
dmut/skipSrc exit=1 errors=2
dmut/storedNotInverted exit=1 errors=16
dmut/wLogNoZ exit=1 errors=3
dmut/wNoXprime exit=1 errors=6
dmut/xImgNoQ exit=1 errors=3
rmut/gen0IsY exit=1 errors=14
rmut/genOff exit=1 errors=4
rmut/noArg1 exit=1 errors=1
rmut/noKind1 exit=1 errors=1
rmut/step0Ximg exit=1 errors=3
rmut/storedArgY exit=1 errors=20
rmut/storedLogNotInv exit=1 errors=7
rmut/wExpNoInvX exit=1 errors=3
rmut/wNoQ exit=1 errors=1
rmut/xImgQ exit=1 errors=3
rmut/zTopIsTop exit=1 errors=2
emut/E1084 exit=1 errors=1
emut/Egw270 exit=1 errors=1
emut/Elog2X exit=1 errors=1
emut/Elogexp exit=1 errors=1
emut/Eq2 exit=1 errors=1
emut/Esqrtlog exit=1 errors=1
```

  **31 of 32 killed; `noKindOk` survives by design.** `noKind1`, `noArg1` and `wNoQ`, which
  survived the review's run on v1, are each killed by exactly one error, at the line of the new
  test (R2 (f), (g), (a)).
- **Rule 3 as signed off on the 25 (v2; review R1):** `~/venvs/risch/bin/python -I
  ~/scratch/review-adr10/fe/corpus_check.py ~/scratch/wt-adr10 ~/scratch/adr10/v2/proto_sub.py
  ~/scratch/adr10/v2/Draft.lean ~/scratch/adr10/v2/Corpus25cc.lean`: 25 rows, each
  `proto=pass rule3=pass`; the rows and the generated Lean equal the reviewer's
  (`corpus_check.txt`, `Corpus25r.lean`, `cmp`).
- **R1 (b) re-run (v2):** `~/venvs/risch/bin/python -I ~/scratch/review-adr10/fe/drive.py
  ~/scratch/wt-adr10 ~/scratch/adr10/v2/proto_sub.py ~/scratch/adr10/v2/Draft.lean <out> <case>`:
  `stepArg`: "prototype cross-check: pass", "ADR 0009 rule 3: pass"; `stepArg:bad` (`e^{2x}`
  written `θ₀³` in step 1's argument): "prototype cross-check: pass", "ADR 0009 rule 3: REFUSE
  step 1 argument differs at x=0.897952". (The reviewer's Lean runs of the two: `integral` and
  `notElementary`, both with `checkSrcS` true.)
- **Failure-site check:** `python3 scripts/check_failure_sites.py <this ADR> --section
  "Pre-sign-off checklist" --draft ~/scratch/adr10/v1/Draft.lean`:

```
ok   row a certificate is accepted whose `X, Y` do not invert `coord` in a realization: checkParamS_sound, checkParamS_unique
ok   row **the stored step 0 fixes a constant** (`log(2·X(t))`, or `θ₀ = e^{x+1}` in the source): checkSrcS_sound, rischSub_refused_iff
ok   row **`x`'s image in `t` is not the realization's `x`** (`z` vs `z/q`): toTS_sound, checkSrcS_sound
ok   row the stored integrand or a later step is not the source: checkSrcS_sound, toTS_sound, rischSub_sound
ok   row a source expression's value is misread (inverse of zero, a generator out of range, `gen 0` vs `z`): toTS_sound, checkSrcS_sound
ok   row **the scale factor is wrong** (`X′` without `1/(qX)`, or without `z`): rischSub_answer_iff, toRealization_ρ
ok   row `w = 0` (`q = 0`, constant `X`): w_ne_zero, exists_subRealization
ok   row the transferred realization changes constants or the derivation: toRealization_ρ, rischSub_answer_iff
ok   row a statement uses `L`'s derivation where the scaled one is meant: rischSub_answer_iff, hasElementaryIntegral_scale_iff, Scaled
ok   row the sub-problem depends on the chosen witness (rule 9c): checkParamS_unique, rischSub_unknown_sound
ok   row the solver's answer is altered on the way out: rischSubCore_answer
ok   row a refusal read as a claim, or confused with `unknown`: rischSub_refused_iff
ok   row no realization exists: exists_subRealization
ok   row internal errors pass through; log towers answer `unknown`: rischSub_ne_internal, rischSub_correct_logTower
failure-site check passed (14 rows, draft /home/claude/scratch/adr10/v1/Draft.lean)
exit 0
```

  Negative control: the first row's cell replaced by `checkParamS_bogus`: "FAIL row … names no
  theorem/lemma of the draft; undeclared: checkParamS_bogus", exit 1.
- **Failure-site check, v2** (`--draft ~/scratch/adr10/v2/Draft.lean`, on this ADR as committed):

```
ok   row a certificate is accepted whose `X, Y` do not invert `coord` in a realization: checkParamS_sound, checkParamS_unique
ok   row **the stored step 0 fixes a constant** (`log(2·X(t))`, or `θ₀ = e^{x+1}` in the source): checkSrcS_sound, rischSub_refused_iff
ok   row **`x`'s image in `t` is not the realization's `x`** (`z` vs `z/q`): toTS_sound, checkSrcS_sound
ok   row the stored integrand or a later step is not the source: checkSrcS_sound, toTS_sound, rischSub_sound
ok   row a source expression's value is misread (inverse of zero, a generator out of range, `gen 0` vs `z`): toTS_sound, checkSrcS_sound
ok   row **the scale factor is wrong** (`X′` without `1/(qX)`, or without `z`): rischSub_answer_iff, toRealization_ρ
ok   row `w = 0` (`q = 0`, constant `X`): w_ne_zero, exists_subRealization
ok   row the transferred realization changes constants or the derivation: toRealization_ρ, rischSub_answer_iff
ok   row a statement uses `L`'s derivation where the scaled one is meant: rischSub_answer_iff, hasElementaryIntegral_scale_iff, Scaled
ok   row the sub-problem depends on the chosen witness (rule 9c): checkParamS_unique, rischSub_unknown_sound
ok   row the solver's answer is altered on the way out: rischSubCore_answer
ok   row a refusal read as a claim, or confused with `unknown`: rischSub_refused_iff
ok   row no realization exists: exists_subRealization
ok   row internal errors pass through; log towers answer `unknown`: rischSub_ne_internal, rischSub_correct_logTower
failure-site check passed (14 rows, draft /home/claude/scratch/adr10/v2/Draft.lean)
exit 0
```

  Negative control (v2): the same first-row replacement: "FAIL row a certificate is accepted
  whose `X, Y` do not invert `coord` in a realization: names no theorem/lemma of the draft;
  undeclared: checkParamS_bogus", exit 1.

## Appendix F3-A: the amendment's Lean draft (`~/scratch/f3/Draft.lean`, verbatim; draft v3)

```lean
import Risch

/-!
# ADRs 0009/0010/0011 amendment F3 (draft v3, signed off 2026-11-10): `integral` states the certificate's
identity

ADR 0010's follow-up F3 (recorded at `8fa8e7e`, on `main` since `88eb056`; covers ADR 0009):
`G0Result.Holds` (ADR 0009's D6) and `SubResult.Holds` (ADR 0010's E6) give `integral` the meaning
`HasElementaryIntegral L (R.srcVal inp.src.f)`. Where the realization field is `C(s)` with
`s′ ∈ C(s)` (ADR 0009 at `m = 0`), every element has an elementary integral, so that meaning holds
whatever the run checked (ADR 0012 review H-1). The amendment: `integral` means **v1's certificate
identity read through the realization**,
`srcVal f = (ρ v)′ + Σ cᵢ·(ρ uᵢ)′/(ρ uᵢ) + Σ_{rs} Σ_{R(α)=0} α·(S(α))′/S(α)`, with `′` the
derivation of `L` (`d/dx`), and `HasElementaryIntegral` as a corollary (G3′, J3s′), as ADR 0012's
E9 and ADR 0013's F5.

The amended definitions are given here under new names (`HoldsF3`) so that the draft compiles next
to the library; the amendment replaces the bodies of `G0Result.Holds` and `SubResult.Holds`, and
G3/J3s keep their text. Only the `integral` clause changes.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.G0

open Risch Risch.Run
open scoped Differential

/-- **A1 (new).** The value in `L` of v1's integral certificate along an embedding `ψ`: the
right side of `checkTowerIntegral`'s identity, with `L`'s derivation. Root sums run over the
distinct roots in `C` (decided classically). -/
noncomputable def certVal {n : ℕ} {T : Tower n} {g : Lvl n} (C : Type u) {L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ψ : Lvl n →+* L) (ic : TowerIntegralCert T g) : L :=
  letI := Classical.decEq C
  (ψ ic.v)′ +
    (ic.logs.map fun cu => ((cu.1 : ℚ) : L) * Differential.logDeriv (ψ cu.2)).sum +
    (ic.roots.map fun rs =>
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))).sum

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **D6 (amended, F3).** What an answer means. `integral`: the source integrand, in `x` and `y`,
is the certificate's value (`certVal` along `ρ`). The other clauses are D6's, unchanged. -/
def G0Result.HoldsF3 {inp : G0Input} (R : OrigRealization inp C L) : G0Result inp → Prop
  | .answer _ _ _ (.integral ic _) => R.srcVal inp.src.f = certVal C R.ρ ic
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True

/-- The integral certificate's identity in a realization (G3's `integral` case, amended). -/
lemma integral_identity {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L)
    (ic : TowerIntegralCert inp.T (gOf inp c)) (h : checkTowerIntegral inp.T (gOf inp c) ic = true) :
    R.srcVal inp.src.f = certVal C R.ρ ic := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
  have key := checkTowerIntegral_sound_gen inp.T ic h (R.toRealization hc hs).ρ
    (R.toRealization hc hs).deriv (R.toRealization hc hs).const (C := C)
  rw [toRealization_gOf] at key
  have hw := R.w_ne_zero hc
  have hpoly : ∀ (p : Polynomial (Lvl inp.m)) (a : L),
      (p.map (R.toRealization hc hs).ρ).eval (Scaled.of a : Scaled L (R.w c)) =
        Scaled.of ((p.map R.ρ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS (R.w c)).comp R.ρ)).eval (Scaled.toS (R.w c) a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L (R.w c)), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv (R.w c)) l
  have hfs : ∀ (s : Finset C) (f : C → Scaled L (R.w c)), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val :=
    fun s f => map_sum (Scaled.ringEquiv (R.w c)) f s
  have hm : ∀ a b : Scaled L (R.w c), (a * b).val = a.val * b.val := fun _ _ => rfl
  have hq : ∀ q : ℚ, ((q : Scaled L (R.w c))).val = (q : L) := fun q =>
    map_ratCast (Scaled.ringEquiv (R.w c)) q
  have h3 : ∀ a : L, (Differential.logDeriv (Scaled.of a : Scaled L (R.w c))).val =
      R.w c * Differential.logDeriv a := fun a => by rw [Scaled.logDeriv_of]
  have h4 : ∀ α : C, (algebraMap C (Scaled L (R.w c)) α) = Scaled.of (algebraMap C L α) :=
    fun _ => rfl
  have e := congrArg Scaled.val key
  simp only [toRealization_ρ, Scaled.val_add, Scaled.val_deriv, hls, hfs, List.map_map,
    Function.comp_def, hm, hq, h3, h4, hpoly] at e
  apply mul_left_cancel₀ hw
  rw [e, certVal]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

/-- **G3 (amended meaning).** Every answer holds in every realization, for every producer (G3's
text, with D6 amended). -/
theorem rischG0_soundF3 (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) : (rischG0With prod inp).HoldsF3 R := by
  unfold rischG0With rischG0Core
  split
  · trivial
  · rename_i c _
    split_ifs with hc hs
    · have hsound := risch_sound inp.T (gOf inp c) (R.toRealization hc hs)
      have hiff := rischG0_answer_iff hc hs R
      show G0Result.HoldsF3 R (.answer c hc hs (risch inp.T (gOf inp c)))
      revert hsound
      cases risch inp.T (gOf inp c) with
      | integral ic h => exact fun _ => integral_identity hc hs R ic h
      | notElementary => exact fun h h' => h (hiff.2.1 h')
      | invalidTower _ => exact fun h => h
      | unknown _ => exact fun _ => trivial
    · trivial
    · trivial

/-- A list sum of Liouville forms is one. -/
lemma hasLF_list_sum' {L : Type u} [Field L] [Differential L] {α : Type*} (l : List α) (f : α → L)
    (h : ∀ a ∈ l, Risch.Hyp.HasLF L (f a)) : Risch.Hyp.HasLF L (l.map f).sum := by
  induction l with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Risch.Hyp.HasLF.add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- A single log term `k·logDeriv u` with `k′ = 0` is a Liouville form. -/
lemma hasLF_log {L : Type u} [Field L] [Differential L] {k : L} (hk : k′ = 0) (u : L) :
    Risch.Hyp.HasLF L (k * Differential.logDeriv u) :=
  ⟨Unit, inferInstance, fun _ => k, fun _ => hk, fun _ => u, 0, by simp⟩

/-- The certificate's value is a Liouville form (rationals and `C` are constants). -/
lemma hasLF_certVal {n : ℕ} {T : Tower n} {g : Lvl n} [CharZero L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (ψ : Lvl n →+* L) (ic : TowerIntegralCert T g) :
    Risch.Hyp.HasLF L (certVal C ψ ic) := by
  classical
  unfold certVal
  have hv : Risch.Hyp.HasLF L (ψ ic.v)′ :=
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, ψ ic.v, by simp⟩
  refine Risch.Hyp.HasLF.add (Risch.Hyp.HasLF.add hv (hasLF_list_sum' _ _ fun cu _ =>
      hasLF_log (Risch.G0.derivation_ratCast _ _) _)) (hasLF_list_sum' _ _ fun rs _ => ?_)
  induction ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset
    using Finset.induction_on with
  | empty => exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Risch.Hyp.HasLF.add (hasLF_log (hconst a) _) ih

/-- **G3′ (new; the corollary).** An `integral` answer gives an elementary integral of the source
(G3, `hasElementaryIntegral_of_liouville`: `ρ`'s rationals and `C`'s roots are constants). -/
theorem rischG0_hasElementaryIntegral (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) {c : ParamCert} {hc : checkParam inp c = true}
    {hs : checkSrc inp c = true} {ic : TowerIntegralCert inp.T (gOf inp c)}
    {h : checkTowerIntegral inp.T (gOf inp c) ic = true}
    (he : rischG0With prod inp = .answer c hc hs (.integral ic h)) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hs := rischG0_soundF3 prod inp R
  rw [he] at hs
  change R.srcVal inp.src.f = certVal C R.ρ ic at hs
  rw [hs]
  exact Risch.Hyp.hasElementaryIntegral_of_hasLF (hasLF_certVal R.const R.ρ ic)

end Risch.G0

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **E6 (amended, F3).** What an answer means. `integral`: the source integrand, in `x`, `θ₀`
and `y`, is the certificate's value along `ρ`. The other clauses are E6's, unchanged. -/
def SubResult.HoldsF3 {inp : SubInput} (R : SubRealization inp C L) : SubResult inp → Prop
  | .answer _ _ _ (.integral ic _) => R.srcVal inp.src.f = certVal C R.ρ ic
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True

lemma integral_identityS {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L)
    (ic : TowerIntegralCert inp.T (gOfS inp c)) (h : checkTowerIntegral inp.T (gOfS inp c) ic = true) :
    R.srcVal inp.src.f = certVal C R.ρ ic := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
  have key := checkTowerIntegral_sound_gen inp.T ic h (R.toRealization hc hs).ρ
    (R.toRealization hc hs).deriv (R.toRealization hc hs).const (C := C)
  rw [toRealization_gOfS] at key
  have hw := R.w_ne_zero hc hs
  have hpoly : ∀ (p : Polynomial (Lvl inp.m)) (a : L),
      (p.map (R.toRealization hc hs).ρ).eval (Scaled.of a : Scaled L (R.w c)) =
        Scaled.of ((p.map R.ρ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS (R.w c)).comp R.ρ)).eval (Scaled.toS (R.w c) a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L (R.w c)), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv (R.w c)) l
  have hfs : ∀ (s : Finset C) (f : C → Scaled L (R.w c)), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val :=
    fun s f => map_sum (Scaled.ringEquiv (R.w c)) f s
  have hm : ∀ a b : Scaled L (R.w c), (a * b).val = a.val * b.val := fun _ _ => rfl
  have hq : ∀ q : ℚ, ((q : Scaled L (R.w c))).val = (q : L) := fun q =>
    map_ratCast (Scaled.ringEquiv (R.w c)) q
  have h3 : ∀ a : L, (Differential.logDeriv (Scaled.of a : Scaled L (R.w c))).val =
      R.w c * Differential.logDeriv a := fun a => by rw [Scaled.logDeriv_of]
  have h4 : ∀ α : C, (algebraMap C (Scaled L (R.w c)) α) = Scaled.of (algebraMap C L α) :=
    fun _ => rfl
  have e := congrArg Scaled.val key
  simp only [Risch.G0.Sub.toRealization_ρ, Scaled.val_add, Scaled.val_deriv, hls, hfs, List.map_map,
    Function.comp_def, hm, hq, h3, h4, hpoly] at e
  apply mul_left_cancel₀ hw
  rw [e, certVal]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

/-- **J3s (amended meaning).** Every answer holds in every realization, for every producer (J3s's
text, with E6 amended). -/
theorem rischSub_soundF3 (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) : (rischSubWith prod inp).HoldsF3 R := by
  unfold rischSubWith rischSubCore
  split
  · trivial
  · rename_i c _
    split_ifs with hc hs
    · have hsound := risch_sound inp.T (gOfS inp c) (R.toRealization hc hs)
      have hiff := rischSub_answer_iff hc hs R
      show SubResult.HoldsF3 R (.answer c hc hs (risch inp.T (gOfS inp c)))
      revert hsound
      cases risch inp.T (gOfS inp c) with
      | integral ic h => exact fun _ => integral_identityS hc hs R ic h
      | notElementary => exact fun h h' => h (hiff.2.1 h')
      | invalidTower _ => exact fun h => h
      | unknown _ => exact fun _ => trivial
    · trivial
    · trivial

/-- **J3s′ (new; the corollary).** An `integral` answer gives an elementary integral of the
source. -/
theorem rischSub_hasElementaryIntegral (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) {c : ParamCert} {hc : checkParamS inp c = true}
    {hs : checkSrcS inp c = true} {ic : TowerIntegralCert inp.T (gOfS inp c)}
    {h : checkTowerIntegral inp.T (gOfS inp c) ic = true}
    (he : rischSubWith prod inp = .answer c hc hs (.integral ic h)) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hs := rischSub_soundF3 prod inp R
  rw [he] at hs
  change R.srcVal inp.src.f = certVal C R.ρ ic at hs
  rw [hs]
  exact Risch.Hyp.hasElementaryIntegral_of_hasLF (hasLF_certVal R.const R.ρ ic)

end Risch.G0.Sub

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **A2 (new; ADR 0011's F1).** The solution of a linear-system witness (`0` for an
inconsistency vector, which no `integral` answer carries). -/
def LinWit.solVal : LinWit → Lvl 0
  | .sol b => b
  | .incons _ => 0

/-- A source accepted by `checkSrcH` names no generator (`toH` refuses `gen`). -/
lemma toH_hasGen {P : Lvl 0} {e : XYExpr} {u : HElt} (he : toH P e = some u) :
    e.hasGen = false := by
  induction e generalizing u with
  | x => rfl
  | y => rfl
  | gen i => cases he
  | rat q => rfl
  | add a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [XYExpr.hasGen, iha ha, ihb hb]
  | neg a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [XYExpr.hasGen, iha ha]
  | mul a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [XYExpr.hasGen, iha ha, ihb hb]
  | inv a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨va, ha, -⟩ := he
    simp [XYExpr.hasGen, iha ha]
  | pow a k iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [XYExpr.hasGen, iha ha]

lemma checkSrcH_hasGen {inp : HypInput} (h : checkSrcH inp = true) : inp.src.hasGen = false := by
  unfold checkSrcH at h
  split at h
  · next u hu => exact toH_hasGen hu
  · cases h

/-- **E7 (amended, F3; ADR 0011's F1; v3: review L-3).** What an answer means. `integral`: the
source names no generator (`srcVal` reads generators as `0`, as E9's), and it is the even part plus
the certificate's antiderivative of the odd part, `(h + b)·y`, differentiated in the realization.
`notElementary`: no generator, and E7's meaning. Refusals unchanged. -/
def HypResult.HoldsF3 {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev c.lin.solVal) * R.y)′
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- **H8 (amended meaning).** Every answer holds in every realization, for every producer (H8's
text, with E7 amended). -/
theorem rischHyp_soundF3 (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).HoldsF3 R := by
  have hold := rischHyp_sound prod inp R
  generalize rischHyp prod inp = r at hold ⊢
  rcases r with ⟨c, h, ⟨b, hb⟩⟩ | ⟨c, h, hl⟩ | why
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, hlin⟩ := h
    simp only [checkLin, hb, Bool.and_eq_true, decide_eq_true_eq] at hlin
    refine ⟨checkSrcH_hasGen hsrc, ?_⟩
    rw [hb, LinWit.solVal, R.srcVal_eq hcur hsrc, add_mul, Derivation.map_add,
      R.deriv_b_y hcur hlin.2, ← R.sub_deriv_eq_cr hcur]
    ring
  · simp only [Bool.and_eq_true] at h
    exact ⟨checkSrcH_hasGen h.1.1.1.2, hold⟩
  · trivial

/-- **H8′ (new; the corollary).** An `integral` answer gives an elementary integral of the source
(H4 for the even part). -/
theorem rischHyp_hasElementaryIntegral (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {c : HypCert}
    {h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) && checkInf inp c &&
      checkLin inp c = true} {hb : ∃ b, c.lin = .sol b}
    (he : rischHyp prod inp = .integral c h hb) : HasElementaryIntegral L R.srcVal := by
  have hid := rischHyp_soundF3 prod inp R
  rw [he] at hid
  replace hid := hid.2
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, -⟩ := h
  have hBy : R.ev inp.B * R.y = ((R.ev c.h + R.ev c.lin.solVal) * R.y)′ := by
    have := hid; rw [R.srcVal_eq hcur hsrc] at this; exact add_left_cancel this
  rw [R.srcVal_eq hcur hsrc]
  exact (hasElementaryIntegral_odd_iff hcur R).1.mpr (hasElementaryIntegral_of_eq_deriv hBy.symm)

end Risch.Hyp
```
