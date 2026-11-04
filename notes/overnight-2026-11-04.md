# Overnight 2026-11-04: summary for the lead

Queue from the lead (2026-11-04, evening): tag `v0.5-total`; the resultant (M-1 remainder);
re-run the fuzz; draft P11 with an independent review. Branch `overnight-0504`.

## 1. Tag `v0.5-total`: done

- Tagged at `67ef20a` (the merge of `m1-gcdu`) and pushed. That commit had passed the local
  full suite (`scripts/fullsuite.sh`, exit 0, "suite passed", 3 min 1 s).
- CI run **41774101972** on `67ef20a` was in progress at tagging. It finished
  `completed success`, so the tag is on a CI-green commit.

## 2. The resultant: profiled; the fix needs your decision

**Profiled** (ADR 0005 "P10c status 12"). One Euclidean resultant over `ℚ(x)` for fuzz case 21
(`deg d = 6`) takes 211 s. Most of that is its last remainder step (128 s), where the
coefficients reach `x`-degree 45 while the resultant itself has `x`-degree 16. This is
coefficient swell, intrinsic to Euclid over `ℚ(x)`. `rtResultantM` needs 12 of these, about 40
minutes.

**Fix found, not applied.** Evaluate in `x` and interpolate: clear denominators, take
resultants over `ℚ` at `D + 1` points (fixed Sylvester sizes, so Mathlib's `resultant_map_map`
applies with no leading-coefficient condition), interpolate, rescale
(`resultant_C_mul_left/right`).
- An unverified prototype takes **37 ms per evaluation and 0.6 s for all 12 points**, against
  about 40 minutes.
- It **equals** the existing routine on case 21 (a test, not a proof).
- The same routine nests at level 2 and above.

**Why I stopped there (your rule).** `rtResultantM`, `logInputs` and the stages are generic in
the coefficient field `K`, and the fast routine needs `K = Frac K'`. Wiring it in requires a
definition change. The options are in the ADR:
- (a) **recommended:** extend `ToRat` with a resultant field and its correctness proof. No
  statement text changes, but the class changes.
- (b) a new class, which adds a binder to about 40 generic statements.
- (c) leave it, as the README already states the limit.

The proof is about 400–700 lines either way.

## 3. Fuzz re-run

Run on `main` at `67ef20a` (the tagged commit): one file per input, 900 s cap, 8 in parallel
(`~/scratch/fuzz-0504/`). This is the reviewer's full set from `~/scratch/review-v05/fuzz/`: 35
level-0/1 files plus the 4-input level-2 file.

| class | inputs | correct | wrong | `unknown` | timed out | time |
|---|---|---|---|---|---|---|
| level 0 | 9 | 9 | 0 | 0 | 0 | 1–2 s each |
| level 1, elementary | 14 | 10 | 0 | 0 | 4 (cases 10, 11, 17, 21) | 2–11 s each for the rest |
| level 1, non-elementary | 12 | 11 | 0 | 0 | 1 (case 26) | 1–5 s each |
| level 2 | 4 | 4 | 0 | 0 | 0 | 26 s for the file |

The review's six slow cases:
- **case 34 now answers `notElementary`, correctly, in 4 s**: fixed by the `gcdU` change;
- **cases 10, 11, 17, 21 and 26 still give no answer in 900 s.** Case 21 was profiled; its time
  is in the resultant (item 2). The others are presumably the same (degree-6 denominators over
  `ℚ(x)`), but I did not profile them.

No wrong answer and no `unknown` anywhere.

## 4. P11 design draft and review

**Draft:** ADR 0005 "P11 design" (P11.1–P11.8) and "P11.9" (the v2 revision); Appendix J has the
Lean statements (`~/scratch/p11/Draft.lean`; elaborates with 0 errors; `sorry` only there).
Bronstein's exp case was extracted with printed-page citations, every formula checked against the
page image (`~/scratch/p11/bronstein-exp.md`; it lists five misprints in the book).

**Main design points.**
- **Split.**
  - **P11a** covers towers with no log step above an exp step. There the exp step needs only the
    non-parametric RDE one level down (p.162), and `a₀` recurses.
  - **P11b** covers log above exp. It needs LimitedIntegrate over an exp level, i.e. the
    parametric exp stages.
- **New pieces:**
  - an RDE driver `rdeX` over three level kinds;
  - the exp special denominator (p.190), the exp degree bound (p.200) and CancelExp (p.213);
  - P9b on log towers;
  - an in-field derivative oracle;
  - the element-form oracle (S31).
- **The element-form question is decided at `j = 0`** (an exp step over `ℚ(x)`). So both P7.5
  controls (§10, §12) and Rothstein's degree-11 example are decided, and `unknown` can only
  arise at `j ≥ 1` through the heuristic's "failed" exit.

**Independent review** (fresh-context sub-agent, rule 10): `~/scratch/review-p11/REPORT.md`,
copied to `notes/reviews/2026-11-04-p11.md` with resolutions. It found 4 High, 5 Medium and
4 Low. All were adopted in v2:
- **H-1:** a false lemma pair (wrong sign in the special denominator's `c̄`, with a
  machine-checked counterexample). Fixed and machine-checked.
- **H-2 to H-4:** three holes in the `unknown` handling:
  - CancelExp stopping on `undecided`;
  - `Option` oracles unable to carry `undecided`;
  - several questions per run.

  Fixed by three-valued oracle answers and by citing a **list** of questions.
- **M-5:** the stages now check a `yes (m, z)` answer; forgeries are rejected (machine-checked).
- **M-1:** the `j = 0` procedure is corrected.

The new failure-site table has 12 rows. Its check passes, and the negative control (the same
table against v1) fails as it should.

**Not done (owed before sign-off):**
- the end-to-end path test through every new stage (checklist item 5, with stand-ins);
- machine-checked honest-input controls (item 3);
- some degenerate rows still prose (`specialDenomExp` with `c = 0`; the CancelExp forgeries).

I did not run a second review of v2. **Estimate:** P11a 6,000–10,000 lines; P11b 3,000–5,000.

## Decisions waiting for you

1. **The resultant (item 2):** (a) extend `ToRat` with a proved resultant (recommended), (b) a
   new class, or (c) leave it (ADR "P10c status 12").
2. **P11 (ADR "P11.8", as revised in P11.9):**
   - the P11a/P11b split;
   - U2: keep `notYetImplemented` for log-above-exp towers until P11b;
   - S31 and the new definitions;
   - **the S17 change of U1 (a)**: `unknown` cites a list of questions;
   - the changes to `RunResG`, `runX` and `risch`;
   - U3 (how to prove `rde_baseChange`).
3. Whether you want a second independent review of v2 before sign-off (the first review's
   findings were substantial).

## Pending CI runs

- **41774101972** (`main` at `67ef20a`, the `v0.5-total` tag): `completed success`.
- The overnight branch adds only documentation (ADR, reviews, notes). Documentation-only pushes
  to `main` start no CI run (`ci.yml` `paths`); see below for the merge.
