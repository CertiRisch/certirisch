# FriCAS on Rubi's algebraic suite, against CertiRisch's recorded answers (2026-12-14)

An untrusted side check, documentation only: nothing in it is a claim beyond the recorded outputs. Per-entry
table: `notes/findings/2026-12-fricas-algebraic-crosscheck.tsv` (3,655 rows). Verbatim FriCAS outputs, scripts and
intermediate data: `~/scratch/fricas-alg/` (not committed).

## 1. Result: CertiRisch and FriCAS agree on every entry both answered

**On all 3,130 entries where CertiRisch has a recorded answer and FriCAS returned a closed form, they agree on
elementary versus non-elementary. There is no disagreement.**

| CertiRisch | FriCAS | entries |
|---|---|---|
| `integral` | an elementary closed form | 2,167 |
| `notElementary` | a closed form with elliptic or Weierstrass functions (`ellipticE`/`ellipticF`, `weierstrassPInverse`/`weierstrassZeta`) | 963 |
| `integral` | a closed form with a non-elementary function | 0 |
| `notElementary` | an elementary closed form | 0 |

"Elementary closed form" means FriCAS's result names no function outside exp, log, the trigonometric and hyperbolic
functions, their inverses and radicals. Neither FriCAS's answers nor CertiRisch's were re-verified here; CertiRisch's
are the recorded answers of its checked runs (§2).

## 2. What was run

**Setup.** FriCAS 1.3.11 built with gcl 2.7.1 (banner timestamp 2025-05-14 17:20:17 UTC), run as
`fricas -nosman` on the project's main machine: AMD Ryzen AI MAX+ 395 (16 cores, 32 threads), 128 GB RAM, Linux
6.19.14. Every run was a light job (`scripts/heavy_run.sh --light`: `rischlight.slice`, at most 2 CPUs together
with every other session's light jobs, `CPUWeight=idle`, `nice 19`), one FriCAS process at a time, each under
`scripts/capped.sh` (memory cap, no swap) and `timeout`. Limits: **60 s and 8 GB** per entry for the full pass;
**30 min and 16 GB** per entry for the rerun of §3.

- **Entries:** the 3,655 entries of Rubi's algebraic test files (`sources/rubi-algebraic/`) whose integrand has a
  radical: the 5,309-entry universe of the reach triage (`~/scratch/scope-gc-answers/reach/reach.json`, 2026-11-20)
  without its 1,642 rational and 12 non-algebraic entries.
- **FriCAS** `integrate(f, x)` on each entry alone, with the setup above. Total 3,315 s of FriCAS time. Each result was recorded with `unparse(…::InputForm)` and classified mechanically:
  error (FriCAS's `>> Error detected` message), timeout, memory cap (`capped.sh`'s `KILLED` line), unevaluated (the
  result contains `integral(`), a closed form with a non-elementary function, or an elementary closed form.
  The classifier's controls: `1/((x+3)(x−5)√(x³+1))` gives "implementation incomplete (residue poly has multiple
  non-linear factors)"; `1/((x+3)√(x³+1))` gives an unevaluated integral; a forced time limit and a forced cap are
  recognized.
- **CertiRisch's answers are records, not re-runs:** every per-entry result file in `corpus/` (`g0q_rubialg`,
  `g0k_rubialg`, `g0f` (checked answers only), `hyp`, `sq`, `sup`, `gc_route` and `gi5b`'s `routeExpr6` column (hint-assisted: its root terms come from Rubi's answers, §3), and
  the triage's records of ADR 0013, 0015 and 0020's routes), plus milestone 3's final corpus run (ADR 0060 S6b,
  `~/scratch/adr60/s6b/body4/`, 752 entries). No two records of one entry disagree. 3,364 entries have a recorded
  answer (2,187 `integral`, 1,177 `notElementary`); 291 have none.
- **Gap:** milestones 1–2's own per-entry corpus answers (161 entries on `superM1` curves) are not in `corpus/`; those
  entries count as answered only where another record covers them.

## 3. CertiRisch answered, FriCAS gave no closed form: 234 entries

FriCAS **never errored and never reported "implementation incomplete"** on an entry CertiRisch answered (nor on
any other entry: its seven errors are in §5).

| FriCAS | CertiRisch `integral` | CertiRisch `notElementary` |
|---|---|---|
| error, or "implementation incomplete" | 0 | 0 |
| timeout (60 s) | 2 | 0 |
| memory cap (8 GB) | 18 | 24 |
| unevaluated | 0 | 190 |

**Where these answers come from** (added 2026-12-21; definitions in `notes/research/producer-provenance.md`).
**27 of the 234 rest only on GI5b's `routeExpr6` records** (12 `integral`, 15 `notElementary`; all 27 are in
`corpus/gi5b_results.json` or `corpus/gi5b_amendB36_results.json`). GI5b's producer builds the certificate's root
terms from Rubi's antiderivative, and Lean checks them (for `notElementary`, Lean subtracts the Rubi-derived log part
before it decides the remainder). So on those 27 the answer is Rubi's, checked by CertiRisch, not one CertiRisch found:
they are no evidence that CertiRisch integrates anything FriCAS cannot. The other 207 have a record found from the
integrand alone (G0-F, milestone 3's `integrateM3`, `hyp`, `sq`, `sup`, `tor`). The 20 `integral` entries are
detailed in `notes/findings/2026-12-fricas-memory-cap-20.md`.

Examples:
- timeout, CertiRisch `integral`: 1.1.2.3:496 `1/((2+3x²)^{1/4}(4+3x²))`, 1.1.2.3:497;
- memory cap, CertiRisch `integral`: 1.1.2.3:241 `1/((1−x²)^{1/3}(3+x²))`, 1.1.2.3:244, 1.1.2.3:247;
- memory cap, CertiRisch `notElementary`: 1.1.2.4:1599 `x⁴/((1−x²)^{1/3}(3+x²))`, 1.1.2.4:1600, 1.1.2.4:1602;
- unevaluated, CertiRisch `notElementary`: 1.1.1.4:190 `√(2−3x)√(1+4x)√(2x−5)/(5x+7)^{7/2}`.

**The 20 `integral` entries rerun with generous limits** (30 min, 16 GB, light job, one at a time):
**on all 20, FriCAS 1.3.11 exhausted 16 GB**, after 52–146 s each (`capped.sh`'s `KILLED` line in every output;
none reached the 30 min limit), including 1.1.2.3:496 and 497, which had timed out at 60 s. This is a statement
about FriCAS 1.3.11 under these limits on this machine only, not about other systems or versions. Outputs: `~/scratch/fricas-alg/rerun20/`.

## 4. FriCAS gave a closed form, CertiRisch has no recorded answer: 219 entries

- **177 elementary closed forms.** By the triage's class: 70 hyperelliptic, 57 superelliptic, 44 that reduce to a
  rational function, 6 nested radicals. By genus: 105 genus 0, 2 genus 1, 70 not computed (integrands with constant
  radicals such as `√3`, nested radicals, or reducing to rational functions).
- **42 closed forms with elliptic functions,** all on integrands with constant radicals (genus 1 by the triage).

**The genus-1 entries.** The first count (six) missed milestone 3's `integral` answers: its dump prints `V`/`BLOCK`
lines for them, not a `RESULT` line. With them counted, four of the six have recorded CertiRisch answers:
1.1.3.4:909 and 912 (`integral`, `notes/findings/2026-12-rubi-pseudo-elliptic.md`), and 1.1.2.4:1637 and 1638
(`integral`). The other two, **1.1.2.4:1471 and 1473** (`x^k·√(3x²−1)/√(2−3x²)`, k = 3, 1), have no answer
recorded:
- the earlier routes refused them: ADR 0011's front end ("rule 1") and ADR 0016's ("component: irrational residue at
  infinity");
- the milestone corpus (ADR 0060's converter) takes only entries with a single radical, so no milestone run saw them.

They are in milestone 3's scope: as `x^k·y/(2−3x²)` on `y² = (3x²−1)(2−3x²)` (squarefree quartic, genus 1; the
conversion checked numerically at two points), `integrateM3` answers **`integral` (3 log blocks)** on both
(`~/scratch/fricas-alg/g1/G1.lean`, run 2026-12-14 on `main` at `3129314f`). That run is this check's, not a corpus
record. The front-end gap is known debt 46 (`notes/known-debt.md`); regression guards for both entries are
queued for a later gate (branch `alg-multirad-guards`).

## 5. Neither answered: 72 entries

50 unevaluated, 14 memory cap, 1 timeout, and FriCAS's only seven errors, all on integrands with constant radicals:
"Denominator not equal to 1" (1.2.2.3:859, 862, 865, 868) and "catdef: division by zero" (1.3.2:17, 18, 97).

## 6. Residue polynomials

FriCAS's algebraic integrator (`intalg.spad`) stops with "implementation incomplete" when the residue polynomial has
several nonlinear factors (`FAIL2`) or, in one branch, a nonlinear factor of trace 0 (`FAIL4`). Each entry's
residue polynomial `R(z)` (the distinct nonzero residues of `f dx`) was classified by its factors over ℚ: residue-free,
all linear, one nonlinear factor (trace 0 or not), several nonlinear factors.

- **Exact, from CertiRisch's own code (911 entries):** every entry on a single-radical curve that ADR 0060's
  converter handles (`spike-tds/curves.json`'s 913 entries, less 2 whose conversion does not match numerically on the
  principal branch: 1.3.2:1598, 1599). A scratch probe (`~/scratch/fricas-alg/exact/ResProbe.lean`, interpreted, light
  job) evaluates what the run factors: on `superM1` curves milestone 2's `resPoly (upper (red inp))` (161 entries); on
  other Kummer curves milestone 3's `resPoly (upper (red K)) * rInf (upper (red K))` with `K = red (normIn inp)`
  (750 entries); and factors it with CertiRisch's `factorQ`. (`resFinP`/`resInfP` are milestone 4's class P route; the
  corpus has no class P entries.) No entry timed out.
- **Numerical, elsewhere (2,744 entries):** residues of `f dx` at every place of the integrand's field by the reach
  triage's contour integrals (`gc_reach.py`, mpmath, 40 digits), `R(z)` from the distinct nonzero residues, its
  coefficients recognized as rationals (denominator at most 10¹¹, error at most 10⁻²⁵; on known-rational
  coefficients the error is 10⁻²⁹ or less), then factored. Controls: `z² + 1/26` for `1/((x+3)√(x³+1))`; several
  factors and a nonzero trace on built examples; π, a lone `√2` and a 10¹²-denominator coefficient are refused.
  Not classified: 316 unrecognized, 77 with constant radicals (residues not over ℚ), 68 nested, 44 that reduce to a
  rational function, 8 with a non-finite contour.
- **Exact against numerical:** on the 911 exact entries, the numerical class agrees on all 893 it recognized; it
  failed to recognize the other 18.

**The 234 entries of §3 by residue class** (exact for 214, numerical for 20):

| FriCAS | class | entries |
|---|---|---|
| unevaluated | residue-free | 124 (107 exact) |
| unevaluated | one nonlinear factor, trace 0 | 57 |
| unevaluated | several nonlinear factors | 9 |
| memory cap | one nonlinear factor, trace 0 | 34 |
| memory cap | several nonlinear factors | 3 |
| memory cap | one nonlinear factor, trace ≠ 0 | 2 |
| memory cap | nested radicals (not classified) | 3 |
| timeout | one nonlinear factor, trace 0 | 2 |

**Over all entries,** FriCAS's outcome against the class: of 1,223 entries with one nonlinear factor of trace 0,
1,081 got an elementary closed form and 15 a non-elementary one, 87 were unevaluated, 37 hit the cap and 3 timed out;
of 172 with several nonlinear factors, 160 got an elementary closed form, 9 were unevaluated and 3 hit the cap. Since
FriCAS raised neither `FAIL2` nor `FAIL4` anywhere, its failures on this suite are resource limits and unevaluated
results, not these two exits.

## 7. Method notes and corrections made during the check

- FriCAS's long results wrap across output lines; the classifier first read only the first line and missed
  `weierstrassZeta` on 1.1.1.3:4105, which briefly looked like a disagreement. Fixed (continuation lines joined;
  every recorded result has balanced parentheses).
- The first numerical classification accepted coefficients with denominators up to 10¹² within 10⁻¹⁸, which almost
  every real number satisfies; it was rerun with the bounds above before any count was used.
- CertiRisch's genus-0 answers are in `g0q_rubialg`, `g0k_rubialg` and `g0f`'s result files, not in the triage's
  "existing" column; reading only that column had undercounted them.
