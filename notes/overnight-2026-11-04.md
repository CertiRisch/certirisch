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

ITEM4

## Decisions waiting for you

DECISIONS

## Pending CI runs

CIRUNS
